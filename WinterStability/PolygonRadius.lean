module

public import WinterStability.WinterBase

@[expose] public section

/-! No bounded finite halfplane polygon can equal its centred inscribed disk.
Choose a slope strictly above the finite set of slopes of its normal vectors. -/
noncomputable section
namespace WinterLaw.Polygon
open Filter Set Topology

theorem long_vector {ι : Type} [Fintype ι] [Nonempty ι] (g : Polygon ι) :
    ∃ y ∈ g.toPyramid.B, g.toPyramid.r < ‖y‖ := by
  let slope (z : Plane) := (z 1) / (z 0)
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ
    (fun i => slope (g.normal i)) Finset.univ_nonempty
  let k := slope (g.normal j) + 1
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
  have hs (i : ι) : @inner ℝ Plane _ (g.normal i) n < 1 := by
    have ne : g.normal i ≠ n := by
      intro he
      have hk := hj i (Finset.mem_univ _)
      rw [he,sk] at hk
      exact not_le.mpr (lt_add_one (slope (g.normal j))) hk
    have H : 0 < ‖g.normal i - n‖^2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne)) _
    rw [norm_sub_sq_real,g.unit,hn] at H
    linarith
  let r := g.toPyramid.r
  have hr : 0 < r := g.toPyramid.rp
  have hinside : ∀ᶠ t in 𝓝[>] r, ∀ i, t * @inner ℝ Plane _ (g.normal i) n < g.offset i := by
    rw [eventually_all]
    intro i
    have hh : r * @inner ℝ Plane _ (g.normal i) n < g.offset i :=
      lt_of_lt_of_le (mul_lt_of_lt_one_right hr (hs i)) (g.minimal i)
    exact (continuousAt_id.mul continuousAt_const).continuousWithinAt.eventually (gt_mem_nhds hh)
  obtain ⟨t,ht,ht'⟩ := (hinside.and eventually_mem_nhdsWithin).exists
  have hgt : r < t := ht'
  refine ⟨t • n, fun i => ?_, ?_⟩
  · rw [real_inner_smul_right]
    exact (ht i).le
  · rw [norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_pos (hr.trans hgt)]
    exact hgt
end WinterLaw.Polygon
#print axioms WinterLaw.Polygon.long_vector
