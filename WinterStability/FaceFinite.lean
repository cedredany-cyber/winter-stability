module

public import WinterStability.FaceEndpoints

@[expose] public section

noncomputable section
namespace FaceWinter
open Real Set
open scoped Pointwise RealInnerProductSpace
set_option maxHeartbeats 1500000

/-- Finite endpoint inequalities against the vertices of the input base. -/
theorem finite_vertices {ι : Type} (φ d v : ι → ℝ)
    (pos : ∀ i, 0<d i) (p : WinterLaw.Pyramid)
    (hull : p.B = convexHull ℝ (Set.range fun i =>
      (!₂[p.h/d i*Real.cos (φ i),p.h/d i*Real.sin (φ i)] : Plane)))
    (test : ∀ i j,
      Real.cos (φ j) * edge (Real.cos (φ i)) (Real.sin (φ i)) (d i) (v i) 0 +
      Real.sin (φ j) * edge (Real.cos (φ i)) (Real.sin (φ i)) (d i) (v i) 1 ≤ d j) :
    (∀ i, !₂[p.h/d i*Real.cos (φ i),p.h/d i*Real.sin (φ i)] ∈ p.B) ∧
    (∀ i, edge (Real.cos (φ i)) (Real.sin (φ i)) (d i) (v i) ∈ p.h • p.E) := by
  constructor
  · intro i
    rw [hull]
    exact subset_convexHull ℝ _ ⟨i,rfl⟩
  intro i
  rw [slope_test,hull]
  let z := edge (Real.cos (φ i)) (Real.sin (φ i)) (d i) (v i)
  have hc : Convex ℝ { x : Plane | ⟪z,x⟫ ≤ p.h } := by
    apply convex_halfSpace_le
    exact ⟨inner_add_right z,fun t x => real_inner_smul_right z x t⟩
  apply convexHull_min _ hc
  rintro _ ⟨j,rfl⟩
  let c := Real.cos (φ j)
  let s := Real.sin (φ j)
  change ⟪z,!₂[p.h/d j*c,p.h/d j*s]⟫ ≤ p.h
  have he : ⟪z,!₂[p.h/d j*c,p.h/d j*s]⟫ = p.h/d j*(c*z 0 + s*z 1) := by
    simp [PiLp.inner_apply,Fin.sum_univ_two]
    ring
  rw [he,div_mul_eq_mul_div,div_le_iff₀ (pos j)]
  exact mul_le_mul_of_nonneg_left (test i j) p.hp.le

lemma chain {ι : Type} [Fintype ι] [DecidableEq ι]
    (l r : ι → ℝ) (σ : Equiv.Perm ι) (first : ι)
    (hl : ∀ i, l i ≤ r i)
    (chain : ∀ i, r i = l (σ i) + (if σ i=first then 2*π else 0)) :
    Pairwise (fun i j => Disjoint (Ioc (l i) (r i)) (Ioc (l j) (r j))) ∧
      (⋃ i, Ioc (l i) (r i)) = Ioc (l first) (l first+2*π) := by
  let J := Ioc (l first) (l first + 2*π)
  let C (x : ℝ) := Finset.univ.filter (fun i => x ∈ Ioc (l i) (r i))
  have count (x : ℝ) : ((C x).card : ℤ) = if x ∈ J then 1 else 0 := by
    let H (a : ℝ) : ℤ := if a < x then 1 else 0
    have ind (a b : ℝ) (h : a ≤ b) :
        (if x ∈ Ioc a b then (1:ℤ) else 0) = H a - H b := by
      unfold H
      simp only [mem_Ioc]
      by_cases ha : a<x
      · by_cases hb : b<x
        · simp [ha,hb,not_le.mpr hb]
        · simp [ha,hb,le_of_not_gt hb]
      · have hb : ¬b<x := fun t => ha (h.trans_lt t)
        simp [ha,hb]
    have rsum := Equiv.sum_comp σ (fun i => H (l i + if i=first then 2*π else 0))
    have step (i : ι) : H (l i) - H (l i + (if i=first then 2*π else 0)) =
        if i=first then (H (l first) - H (l first + 2*π)) else 0 := by
      by_cases h : i=first <;> simp [h]
    unfold C J
    rw [Finset.natCast_card_filter]
    simp_rw [fun i => ind (l i) (r i) (hl i),chain]
    rw [Finset.sum_sub_distrib,rsum,← Finset.sum_sub_distrib]
    simp_rw [step]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
    exact (ind _ _ (by linarith [Real.pi_pos])).symm
  have mem (x : ℝ) (i : ι) : i ∈ C x ↔ x ∈ Ioc (l i) (r i) := by simp [C]
  have yes (x : ℝ) (hx : x ∈ J) : (C x).card = 1 := by
    have h := count x
    rw [if_pos hx] at h
    exact_mod_cast h
  have no (x : ℝ) (hx : x ∉ J) : C x = ∅ := by
    have h := count x
    rw [if_neg hx] at h
    apply Finset.card_eq_zero.mp
    exact_mod_cast h
  constructor
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    have hi := (mem x i).mpr hxi
    have hj := (mem x j).mpr hxj
    by_cases h : x ∈ J
    · obtain ⟨k,hk⟩ := Finset.card_eq_one.mp (yes x h)
      simp only [hk,Finset.mem_singleton] at hi hj
      exact hij (hi.trans hj.symm)
    · rw [no x h] at hi
      simp at hi
  · ext x
    change x ∈ _ ↔ x ∈ J
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      apply Classical.byContradiction
      intro hn
      have hh := (mem x i).mpr hi
      rw [no x hn] at hh
      simp at hh
    · intro hx
      obtain ⟨k,hk⟩ := Finset.card_eq_one.mp (yes x hx)
      exact mem_iUnion.mpr ⟨k,(mem x k).mp (by simp [hk])⟩

theorem angular_chain {ι : Type} [Fintype ι] [DecidableEq ι] (φ d u v : ι → ℝ)
    (σ : Equiv.Perm ι) (first : ι) (pos : ∀ i, 0<d i) (ordered : ∀ i, u i < v i)
    (consecutive : ∀ i, φ i + bearing (d i) (v i) =
      φ (σ i) + bearing (d (σ i)) (u (σ i)) + (if σ i=first then 2*π else 0)) :
    (Pairwise fun i j =>
      Disjoint (arc (φ i) (d i) (u i) (v i)) (arc (φ j) (d j) (u j) (v j))) ∧
    (⋃ i, arc (φ i) (d i) (u i) (v i)) =
      Set.Ioc (φ first + bearing (d first) (u first)) (φ first + bearing (d first) (u first) + 2*π) := by
  apply chain _ _ σ first _ consecutive
  intro i
  exact add_le_add_right (Real.arctan_strictMono.monotone
    (div_le_div_of_nonneg_right (ordered i).le (pos i).le)) _
theorem ordered_chain {ι : Type} [Fintype ι] [DecidableEq ι] (φ d u v : ι → ℝ)
    (σ : Equiv.Perm ι) (first : ι) (pos : ∀ i, 0<d i) (ordered : ∀ i, u i < v i)
    (join : ∀ i, edge (Real.cos (φ i)) (Real.sin (φ i)) (d i) (v i) =
      edge (Real.cos (φ (σ i))) (Real.sin (φ (σ i))) (d (σ i)) (u (σ i)))
    (order : ∀ i, φ (σ i) + (if σ i=first then 2*π else 0) ∈ Set.Ioo (φ i) (φ i + π)) :
    (Pairwise fun i j =>
      Disjoint (arc (φ i) (d i) (u i) (v i)) (arc (φ j) (d j) (u j) (v j))) ∧
    (⋃ i, arc (φ i) (d i) (u i) (v i)) =
      Set.Ioc (φ first + bearing (d first) (u first)) (φ first + bearing (d first) (u first) + 2*π) := by
  apply angular_chain φ d u v σ first pos ordered
  intro i
  have h₁ := edge_ray (φ i) (pos i) (v i)
  rw [join i] at h₁
  have h₂ : onRay (edge (Real.cos (φ (σ i))) (Real.sin (φ (σ i))) (d (σ i)) (u (σ i)))
      (φ (σ i) + bearing (d (σ i)) (u (σ i)) + if σ i=first then 2*π else 0) := by
    obtain ⟨r,hr,hx,hy⟩ := edge_ray (φ (σ i)) (pos (σ i)) (u (σ i))
    refine ⟨r,hr,?_,?_⟩
    · split_ifs <;> simp only [Real.cos_add_two_pi,add_zero] <;> exact hx
    · split_ifs <;> simp only [Real.sin_add_two_pi,add_zero] <;> exact hy
  refine onRay_unique (β := φ i - π/2) ?_ ?_ h₁ h₂
  · unfold bearing
    constructor
    · linarith [Real.neg_pi_div_two_lt_arctan (v i/d i)]
    · linarith [Real.arctan_lt_pi_div_two (v i/d i),Real.pi_pos]
  · unfold bearing
    constructor
    · linarith [(order i).1,Real.neg_pi_div_two_lt_arctan (u (σ i)/d (σ i))]
    · linarith [(order i).2,Real.arctan_lt_pi_div_two (u (σ i)/d (σ i))]
end FaceWinter
#print axioms FaceWinter.finite_vertices
#print axioms FaceWinter.chain
#print axioms FaceWinter.angular_chain
#print axioms FaceWinter.ordered_chain
