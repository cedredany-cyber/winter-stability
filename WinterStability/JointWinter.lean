module

public import WinterStability.FacePrimal
public import WinterStability.OptimalWinter

@[expose] public section

noncomputable section
namespace FaceWinter
open Real Set WinterLaw ConeWinter
open scoped RealInnerProductSpace
set_option maxHeartbeats 1300000

lemma long_hull {ι : Type} [Fintype ι] [Nonempty ι]
    (p : WinterLaw.Pyramid) (V : ι → Plane) (hull : p.B = convexHull ℝ (range V)) :
    ∃ y ∈ p.B, p.r < ‖y‖ := by
  let slope (z : Plane) := (z 1) / (z 0)
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ
    (fun i => slope (V i)) Finset.univ_nonempty
  let k := slope (V j) + 1
  let m : Plane := !₂[1,k]
  have hm : 0 < ‖m‖ := norm_pos_iff.mpr (by
    intro he
    have H := congrArg (fun z : Plane => z 0) he
    exact one_ne_zero (show (1:ℝ) = 0 from H))
  let n : Plane := ‖m‖⁻¹ • m
  have hn : ‖n‖ = 1 := by
    unfold n
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact inv_mul_cancel₀ hm.ne'
  have sk : slope n = k := by
    change (‖m‖⁻¹ * k) / (‖m‖⁻¹ * 1) = k
    field_simp
  by_contra! h
  have hr := p.rp
  have hs (i : ι) : ⟪V i,n⟫ < p.r := by
    have ne : V i ≠ p.r • n := by
      intro he
      have hk := hj i (Finset.mem_univ _)
      have ht : slope (p.r • n) = k := by
        rw [← sk]
        change (p.r * n 1)/(p.r * n 0) = (n 1)/(n 0)
        exact mul_div_mul_left _ _ hr.ne'
      rw [he,ht] at hk
      exact not_le.mpr (lt_add_one (slope (V j))) hk
    have H := h (V i) (by rw [hull]; exact subset_convexHull ℝ _ ⟨i,rfl⟩)
    have H' : 0 < ‖V i - p.r • n‖^2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne)) _
    rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,hn,Real.norm_eq_abs,abs_of_pos hr] at H'
    apply (mul_lt_mul_iff_right₀ hr).mp
    nlinarith [norm_nonneg (V i)]
  have hc : Convex ℝ { x : Plane | ⟪x,n⟫ < p.r } := by
    apply convex_halfSpace_lt
    exact ⟨fun x y => inner_add_left x y n,fun t x => real_inner_smul_left x n t⟩
  have hh : p.B ⊆ { x : Plane | ⟪x,n⟫ < p.r } := by
    rw [hull]
    apply convexHull_min _ hc
    rintro _ ⟨i,rfl⟩
    exact hs i
  have H : ⟪p.r • n,n⟫ < p.r := hh (p.disk (by
    simp [Metric.mem_closedBall,norm_smul,hn,Real.norm_eq_abs,abs_of_pos hr]))
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq,hn,one_pow,mul_one] at H
  exact lt_irrefl _ H

/-- Both strict bounds in terms of actual angles of incident faces.
No presentation of the base by halfplanes is needed. -/
theorem face_bounds {ι : Type} [Fintype ι] [DecidableEq ι] (p : WinterLaw.Pyramid)
    (φ d : ι → ℝ) (σ : Equiv.Perm ι) (first : ι)
    (pos : ∀ i, 0<d i)
    (order : ∀ i, φ (σ i) + (if σ i=first then 2*π else 0) ∈ Set.Ioo (φ i) (φ i + π))
    (hull : p.B = convexHull ℝ (Set.range fun i =>
      (!₂[p.h/d i*Real.cos (φ i),p.h/d i*Real.sin (φ i)] : Plane)))
    (left : ∀ i k, 0 ≤ orient φ d i (σ i) k)
    (strict : ∀ i, 0 < orient φ d i (σ i) (σ (σ i))) :
    p.angularDefect = byFaces p φ d σ ∧
    floorW (OptimalWinter.scale p) < byFaces p φ d σ / (p.A*p.h^2) ∧
    byFaces p φ d σ / (p.A*p.h^2) < OptimalWinter.ceilingW (OptimalWinter.scale p) := by
  letI : Nonempty ι := ⟨first⟩
  have he := primal p φ d σ first pos order hull left strict
  refine ⟨he,?_⟩
  rw [← he, ← show OptimalWinter.ratio p = p.angularDefect / (p.A*p.h^2) from rfl,
    OptimalWinter.ratio_eq,OptimalWinter.scale_eq]
  obtain ⟨c,hc,hc',hv⟩ := OptimalWinter.cube_parameter p.X
  rw [← hv]
  exact ⟨lower_for p (long_hull p _ hull),upper p hc hc'⟩

end FaceWinter
#print axioms FaceWinter.long_hull
#print axioms FaceWinter.face_bounds
