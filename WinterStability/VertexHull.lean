module

public import WinterStability.AutoDefs
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section
open WinterLaw FixedWinter Set
open scoped RealInnerProductSpace
namespace AutoWinter
set_option maxHeartbeats 1500000

private lemma det_pair (u v x y : Plane) :
    det u v * det x y = ⟪u,x⟫ * ⟪v,y⟫ - ⟪u,y⟫ * ⟪v,x⟫ := by
  simp only [det,SharpExamples.inner2]
  ring

/-- On a supporting line the two nonnegative Cramer coefficients sum to one. -/
private lemma segment_coord {a b z u : Plane} (hd : 0 < det a b)
    (ha : ⟪u,a⟫ = 1) (hb : ⟪u,b⟫ = 1) (hz : ⟪u,z⟫ = 1)
    (h₁ : 0 ≤ det a z) (h₂ : 0 ≤ det z b) : z ∈ segment ℝ a b := by
  let α := det z b / det a b
  let β := det a z / det a b
  have he : α • a + β • b = z := by
    ext i
    change α * a i + β * b i = z i
    unfold α β
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff hd.ne']
    fin_cases i
    · change det z b * a 0 + det a z * b 0 = z 0 * det a b
      unfold det
      ring
    · change det z b * a 1 + det a z * b 1 = z 1 * det a b
      unfold det
      ring
  refine ⟨α,β,div_nonneg h₂ hd.le,div_nonneg h₁ hd.le,?_,he⟩
  have e : ⟪u,α • a + β • b⟫ = ⟪u,z⟫ := congrArg (fun t : Plane => ⟪u,t⟫) he
  rwa [inner_add_right,real_inner_smul_right,real_inner_smul_right,ha,hb,hz,
    mul_one,mul_one] at e

/-- Every ray meets a supporting line. Boundedness rules out a nonpositive
maximum of the linear forms in that direction. -/
private lemma reach_side {s : Finset Plane} [Nonempty (↥s)]
    (hb : Bornology.IsBounded (region s)) {z : Plane} (hz : z ≠ 0) :
    ∃ m : ℝ, 0 < m ∧ (z ∈ region s → m ≤ 1) ∧ m⁻¹ • z ∈ region s ∧
      ∃ i : ↥s, ⟪(i : Plane),m⁻¹ • z⟫ = 1 := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun j : ↥s => ⟪(j : Plane),z⟫) Finset.univ_nonempty
  let m := ⟪(i : Plane),z⟫
  have hmax (u : Plane) (hu : u ∈ s) : ⟪u,z⟫ ≤ m :=
    hi ⟨u,hu⟩ (Finset.mem_univ _)
  have hm : 0 < m := by
    by_contra! h
    obtain ⟨D,hD,hbound⟩ := hb.exists_pos_norm_le
    let t := (D+1) / ‖z‖
    have hn := norm_pos_iff.mpr hz
    have ht : 0 < t := div_pos (by linarith) hn
    have htz : t • z ∈ region s := by
      intro u hu
      rw [real_inner_smul_right]
      exact (mul_nonpos_of_nonneg_of_nonpos ht.le ((hmax u hu).trans h)).trans zero_le_one
    have he := hbound _ htz
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht,show t * ‖z‖ = D+1 from
      div_mul_cancel₀ _ hn.ne'] at he
    linarith
  refine ⟨m,hm,fun h => h _ i.property,?_,i,?_⟩
  · intro u hu
    rw [real_inner_smul_right,inv_mul_le_iff₀ hm,mul_one]
    exact hmax u hu
  · rw [real_inner_smul_right]
    exact inv_mul_cancel₀ hm.ne'

/-- Intersections of consecutive supporting lines generate the entire
bounded region. The ordering and the intersections need no prior hull equality. -/
theorem hull {s : Finset Plane} [Nonempty (↥s)] (hb : Bornology.IsBounded (region s))
    (σ : Equiv.Perm (↥s)) (w : (↥s) → Plane)
    (hd : ∀ i : ↥s, 0 < det (i : Plane) (σ i : Plane))
    (hw : ∀ i : ↥s, w i ∈ region s)
    (h1 : ∀ i : ↥s, ⟪(i : Plane), w i⟫ = 1)
    (h2 : ∀ i : ↥s, ⟪(σ i : Plane), w i⟫ = 1)
    (hp : ∀ i : ↥s, 0 < det (w i) (w (σ i))) :
    region s = convexHull ℝ (Set.range w) := by
  let K := convexHull ℝ (Set.range w)
  have cv : Convex ℝ K := convex_convexHull _ _
  have side (z : Plane) (hz : z ∈ region s) (i : ↥s) (he : ⟪(i : Plane),z⟫ = 1) :
      z ∈ K := by
    obtain ⟨j,rfl⟩ := σ.surjective i
    have hleft : 0 ≤ det (w j) z := by
      apply (mul_le_mul_iff_right₀ (hd j)).mp
      rw [mul_zero,det_pair,h1 j,h2 j,he]
      linarith [hz _ j.property]
    have hright : 0 ≤ det z (w (σ j)) := by
      apply (mul_le_mul_iff_right₀ (hd (σ j))).mp
      rw [mul_zero,det_pair,h1 (σ j),h2 (σ j),he]
      linarith [hz _ (σ (σ j)).property]
    exact segment_subset_convexHull (Set.mem_range_self j) (Set.mem_range_self (σ j))
      (segment_coord (hp j) (h2 j) (h1 (σ j)) he hleft hright)
  have zeroK : (0 : Plane) ∈ K := by
    obtain ⟨i⟩ := (inferInstance : Nonempty (↥s))
    have hn : w i ≠ 0 := by
      intro e
      have hh := h1 i
      simp [e] at hh
    obtain ⟨m,hm,_,hr,j,hj⟩ := reach_side hb (neg_ne_zero.mpr hn)
    have hsum : 0 < 1+m := by linarith
    have hmem := cv (side (w i) (hw i) i (h1 i)) (side _ hr j hj)
      (div_nonneg zero_le_one hsum.le) (div_nonneg hm.le hsum.le)
      (by rw [← add_div,div_self hsum.ne'])
    rw [smul_smul,show m/(1+m)*m⁻¹=1/(1+m) by field_simp <;> ring,smul_neg,add_neg_cancel] at hmem
    exact hmem
  apply Set.Subset.antisymm
  · intro z hz
    by_cases hn : z = 0
    · exact hn.symm ▸ zeroK
    obtain ⟨m,hm,hle,hr,j,hj⟩ := reach_side hb hn
    have hmem := cv (side _ hr j hj) zeroK hm.le (sub_nonneg.mpr (hle hz))
      (show m + (1-m) = 1 by ring)
    rwa [smul_inv_smul₀ hm.ne',smul_zero,add_zero] at hmem
  · apply convexHull_min
    · rintro _ ⟨i,rfl⟩
      exact hw i
    · intro a ha b hb' u v hu hv huv x hx
      rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
      linarith [mul_le_mul_of_nonneg_left (ha _ hx) hu,mul_le_mul_of_nonneg_left (hb' _ hx) hv]

end AutoWinter
#print axioms AutoWinter.hull
