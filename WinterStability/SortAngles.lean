module

public import WinterStability.AutoDefs

@[expose] public section

/-! The successor of an active normal is the first direction strictly after
it on the positively oriented circle. Boundedness rules out angular gaps
of at least half a turn. -/
noncomputable section
namespace AutoWinter
open WinterLaw FixedWinter Real Set
open scoped RealInnerProductSpace
set_option maxHeartbeats 1400000

private lemma same_direction {s : Finset Plane} (ha : active s) {u v : Plane}
    (hu : u ∈ s) (hv : v ∈ s) {θ : ℝ} (h : FaceWinter.onRay u θ)
    (k : FaceWinter.onRay v θ) : u = v := by
  by_contra hn
  obtain ⟨r, hr, h₀, h₁⟩ := h
  obtain ⟨t, ht, k₀, k₁⟩ := k
  have prop (w : Plane) : t * ⟪u,w⟫ = r * ⟪v,w⟫ := by
    rw [SharpExamples.inner2, SharpExamples.inner2, h₀, h₁, k₀, k₁]
    ring
  obtain ⟨x, hux, hx⟩ := ha u hu
  obtain ⟨y, hvy, hy⟩ := ha v hv
  have px := prop x
  have py := prop y
  rw [hux, mul_one] at px
  rw [hvy, mul_one] at py
  linarith [mul_lt_mul_of_pos_left (hx v hv (Ne.symm hn)) hr,
    mul_lt_mul_of_pos_left (hy u hu hn) ht]

/-- Every oriented normal has some normal strictly to its left. -/
theorem has_left {s : Finset Plane} (hb : Bornology.IsBounded (region s))
    {u : Plane} (hu : 0 < ‖u‖) : ∃ v ∈ s, 0 < det u v := by
  by_contra! h
  let w : Plane := !₂[-u 1,u 0]
  have hw : w ≠ 0 := by
    intro he
    have h₀ : -u 1 = 0 := congrArg (fun z : Plane => z 0) he
    have h₁ : u 0 = 0 := congrArg (fun z : Plane => z 1) he
    apply (norm_pos_iff.mp hu)
    ext i
    fin_cases i
    · exact h₁
    · exact neg_eq_zero.mp h₀
  obtain ⟨D,hD,hbound⟩ := hb.exists_pos_norm_le
  have hnorm := norm_pos_iff.mpr hw
  let t := (D+1)/‖w‖
  have ht : 0 < t := by unfold t; positivity
  have hm : t • w ∈ region s := by
    intro v hv
    have hvw : ⟪v,w⟫ = det u v := by
      rw [SharpExamples.inner2]
      change v 0 * -u 1 + v 1 * u 0 = u 0 * v 1 - u 1 * v 0
      ring
    rw [real_inner_smul_right, hvw]
    exact (mul_nonpos_of_nonneg_of_nonpos ht.le (h v hv)).trans zero_le_one
  have bad := hbound _ hm
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht] at bad
  unfold t at bad
  rw [div_mul_cancel₀ _ hnorm.ne'] at bad
  linarith

private lemma sin_of_det {u v : Plane} {a b : ℝ} (hu : FaceWinter.onRay u a)
    (hv : FaceWinter.onRay v b) (h : 0 < det u v) : 0 < Real.sin (b-a) := by
  obtain ⟨r, hr, h₀, h₁⟩ := hu
  obtain ⟨t, ht, k₀, k₁⟩ := hv
  apply pos_of_mul_pos_right _ (mul_pos hr ht).le
  have eq : r * t * Real.sin (b-a) = det u v := by
    unfold det
    rw [Real.sin_sub,h₀,h₁,k₀,k₁]
    ring
  rwa [eq]

private def nextAngle (a b : ℝ) : ℝ := if a < b then b else b + 2*π

private lemma nextAngle_bounds {a b : ℝ} (ha : a ∈ Ioc 0 (0+2*π))
    (hb : b ∈ Ioc 0 (0+2*π)) : nextAngle a b ∈ Ioc a (a+2*π) := by
  unfold nextAngle
  split_ifs with h
  · exact ⟨h,by linarith [ha.1,hb.2]⟩
  · exact ⟨by linarith [ha.2,hb.1],by linarith⟩

private lemma on_nextAngle {a b : ℝ} {u : Plane} (hu : FaceWinter.onRay u b) :
    FaceWinter.onRay u (nextAngle a b) := by
  unfold nextAngle
  split_ifs
  · exact hu
  · simpa only [FaceWinter.onRay,Real.cos_add_two_pi,Real.sin_add_two_pi] using hu

private lemma less_pi {a b : ℝ} (h : b ≤ a + 2*π)
    (hs : 0 < Real.sin (b-a)) : b < a+π := by
  by_contra! h'
  have k := Real.sin_nonneg_of_nonneg_of_le_pi
    (show 0 ≤ b-a-π by linarith) (show b-a-π ≤ π by linarith)
  rw [Real.sin_sub_pi] at k
  linarith


/-- Ordering directions needs only the exposed-side witnesses and boundedness.
The first normal represents the cut used to lift the angles to the real line. -/
theorem sorted {s : Finset Plane} [Nonempty (↥s)] [DecidableEq (↥s)]
    (ha : active s) (hb : Bornology.IsBounded (region s)) :
    ∃ (φ : (↥s) → ℝ) (σ : Equiv.Perm (↥s)) (first : ↥s),
      (∀ i : ↥s, FaceWinter.onRay (i : Plane) (φ i)) ∧
      (∀ i, φ (σ i) + (if σ i=first then 2*π else 0) ∈ Ioo (φ i) (φ i+π)) ∧
      (∀ i k : ↥s, ¬ (0 < det (i : Plane) (σ i : Plane) ∧ 0 < det (i : Plane) (k : Plane) ∧
        0 < det (k : Plane) (σ i : Plane))) := by
  classical
  choose φ hφ ray using fun (i : ↥s) =>
    FaceWinter.onRay_exists (norm_pos_iff.mp (normal_pos ha i.property)) 0
  have inj : Function.Injective φ := by
    intro i j e
    have r := ray j
    rw [← e] at r
    exact Subtype.ext (same_direction ha i.property j.property (ray i) r)
  obtain ⟨first, _, firstmin⟩ :=
    Finset.exists_min_image Finset.univ φ Finset.univ_nonempty
  have minimal (i : ↥s) : ∃ j, ∀ k, nextAngle (φ i) (φ j) ≤ nextAngle (φ i) (φ k) := by
    obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ
      (fun j => nextAngle (φ i) (φ j)) Finset.univ_nonempty
    exact ⟨j, fun k => hj k (Finset.mem_univ _)⟩
  choose σ hmin using minimal
  have lift (i : ↥s) :
      nextAngle (φ i) (φ (σ i)) = φ (σ i) + (if σ i = first then 2*π else 0) := by
    have hi := firstmin i (Finset.mem_univ _)
    have hsmall := hmin i first
    unfold nextAngle at hsmall ⊢
    rw [if_neg (not_lt.mpr hi)] at hsmall
    by_cases h : φ i < φ (σ i)
    · have hne : σ i ≠ first := by
        intro E
        rw [E] at h
        linarith
      rw [if_pos h, if_neg hne, add_zero]
    · rw [if_neg h] at hsmall
      have eq : σ i = first := inj (by linarith [firstmin (σ i) (Finset.mem_univ _)])
      rw [if_neg h, if_pos eq]
  have bounds (i j : ↥s) := nextAngle_bounds (hφ i) (hφ j)
  have ahead (i j : ↥s) (lt : φ i < φ j) : σ i ≠ σ j := by
    intro eq
    have le := hmin i j
    rw [show nextAngle (φ i) (φ j) = φ j from if_pos lt,lift i,eq, ← lift j] at le
    exact not_lt.mpr le (bounds j (σ j)).1
  have sinj : Function.Injective σ := by
    intro i j e
    rcases lt_trichotomy (φ i) (φ j) with h|h|h
    · exact (ahead i j h e).elim
    · exact inj h
    · exact (ahead j i h e.symm).elim
  have small (i k : ↥s) (h : 0 < det (i : Plane) (k : Plane)) :
      nextAngle (φ i) (φ k) < φ i + π :=
    less_pi (bounds i k).2 (sin_of_det (ray i) (on_nextAngle (ray k)) h)
  have upper (i : ↥s) : nextAngle (φ i) (φ (σ i)) < φ i + π := by
    obtain ⟨v,hv,h⟩ := has_left hb (normal_pos ha i.property)
    exact lt_of_le_of_lt (hmin i ⟨v,hv⟩) (small i ⟨v,hv⟩ h)
  refine ⟨φ,Equiv.ofBijective σ ⟨sinj,Finite.surjective_of_injective sinj⟩,first,ray,?_,?_⟩
  · intro i
    change φ (σ i) + (if σ i=first then 2*π else 0) ∈ Ioo (φ i) (φ i+π)
    rw [← lift i]
    exact ⟨(bounds i (σ i)).1, upper i⟩
  · rintro i k ⟨_,hk,hk'⟩
    have a := small i k hk
    have b := sin_of_det (on_nextAngle (a:=φ i) (ray k)) (on_nextAngle (a:=φ i) (ray (σ i))) hk'
    have nonneg := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr (hmin i k))
      (show nextAngle (φ i) (φ k) - nextAngle (φ i) (φ (σ i)) ≤ π by
        linarith [(bounds i (σ i)).1])
    rw [← neg_sub, Real.sin_neg] at b
    linarith

end AutoWinter

#print axioms AutoWinter.has_left
#print axioms AutoWinter.sorted
