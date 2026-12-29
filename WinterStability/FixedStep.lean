module

public import WinterStability.ExtraSide
public import WinterStability.CloseMean

@[expose] public section

noncomputable section
open WinterLaw Set
open scoped RealInnerProductSpace
set_option maxHeartbeats 1300000
namespace FixedWinter

/-- Adding a side while keeping both h and the *exact* centred radius. -/
theorem one_more {p : Pyramid} {n : ℕ} (hn : 0 < n) (hs : sides p n)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ q : Pyramid, sides q (n+1) ∧ q.h = p.h ∧ q.r = p.r ∧ |q.M-p.M| < δ := by
  classical
  obtain ⟨s,hc,hB,ha⟩ := hs
  obtain ⟨v,hv,hm⟩ := Finset.exists_max_image s (fun u => ‖u‖)
    (Finset.card_pos.mp (hc.symm ▸ hn))
  have vv : v ∈ p.E := by
    intro w hw
    rw [hB] at hw
    exact hw v hv
  obtain ⟨t,ht,close⟩ := close_mean p hd
  obtain ⟨D,hD,hbound⟩ := p.bounded.exists_pos_norm_le
  obtain ⟨z,hz,hzn,hzv,ha'⟩ := extra ha hv (normal_pos ha hv) hm
    (div_pos (sub_pos.mpr ht) hD)
  have cut (w : Plane) (hw : w ∈ p.B) : ⟪z,w⟫ ≤ t := by
    have hi := real_inner_le_norm (z-v) w
    rw [inner_sub_left] at hi
    have h := mul_le_mul_of_nonneg_left (hbound w hw) (norm_nonneg (z-v))
    linarith [vv w hw,(lt_div_iff₀ hD).mp hzv]
  let b := region (insert z s)
  have sub : b ⊆ p.B := by
    rw [hB]
    intro w hw u hu
    exact hw u (Finset.mem_insert_of_mem hu)
  have disk : Metric.closedBall (0 : Plane) p.r ⊆ b := by
    intro w hw u hu
    rcases Finset.mem_insert.mp hu with rfl|hu
    · have h : ‖w‖ ≤ p.r := by simpa [Metric.mem_closedBall] using hw
      apply (real_inner_le_norm _ _).trans
      rw [hzn]
      exact (mul_le_mul_of_nonneg_left h (norm_nonneg v)).trans
        ((le_div_iff₀ p.rp).mp (p.radius vv))
    · have hb := p.disk hw
      rw [hB] at hb
      exact hb u hu
  let q : Pyramid := {
    B := b, h := p.h, r := p.r, hp := p.hp, rp := p.rp
    disk := disk, bounded := p.bounded.subset sub
    support := by
      obtain ⟨u,hu,hu'⟩ := p.support
      exact ⟨u,hu,fun w hw => hu' w (sub hw)⟩ }
  refine ⟨q,⟨insert z s, by simp [hz,hc],rfl,ha'⟩,
    rfl,rfl,close q rfl (fun _ hu w hw => hu w (sub hw)) ?_⟩
  have ht0 : 0 < t := by linarith
  intro u hu
  refine ⟨t⁻¹ • u,?_,smul_inv_smul₀ ht0.ne' u⟩
  intro w hw
  rw [real_inner_smul_left,← real_inner_smul_right]
  apply hu
  intro a h
  rw [real_inner_smul_right,inv_mul_le_iff₀ ht0,mul_one]
  rcases Finset.mem_insert.mp h with rfl|h
  · exact cut w hw
  · rw [hB] at hw
    exact (hw a h).trans ht.le

/-- The order of quantifiers allows arbitrarily thin starting triangles. -/
theorem approximate {p : Pyramid} (hs : sides p 3)
    {n : ℕ} (hn : 3 ≤ n) {δ : ℝ} (hd : 0 < δ) :
    ∃ q : Pyramid, sides q n ∧ q.h = p.h ∧ q.r = p.r ∧ |q.M-p.M| < δ := by
  induction n, hn using Nat.le_induction generalizing δ with
  | base => exact ⟨p,hs,rfl,rfl,by simpa using hd⟩
  | succ n h ih =>
    obtain ⟨b,hb,hbh,hbr,hbm⟩ := ih (half_pos hd)
    obtain ⟨q,hq,hqh,hqr,hqm⟩ := one_more (by omega) hb (half_pos hd)
    refine ⟨q,hq,hqh.trans hbh,hqr.trans hbr,?_⟩
    rw [abs_lt] at hbm hqm ⊢
    constructor <;> linarith

end FixedWinter
#print axioms FixedWinter.one_more
#print axioms FixedWinter.approximate
