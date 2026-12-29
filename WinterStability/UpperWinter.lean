module

public import WinterStability.CompareWinter

@[expose] public section

noncomputable section
set_option maxHeartbeats 1300000
open MeasureTheory Set Filter Topology WinterLaw
open scoped Pointwise RealInnerProductSpace
namespace ConeWinter

def shadow (p : Pyramid) (e z : Plane) := weight ((p.h * ⟪z,e⟫)^2)
lemma cshadow (p : Pyramid) (e : Plane) : Continuous (shadow p e) := by
  unfold shadow weight
  fun_prop (disch := intros; positivity)
lemma orthog (e : Plane) (he : ‖e‖ = 1) :
    ∃ w : Plane, ⟪w,e⟫ = 0 ∧ 0 < ‖w‖ := by
  let w : Plane := !₂[-e 1, e 0]
  have hw : w 0 = -e 1 := rfl
  have hw' : w 1 = e 0 := rfl
  refine ⟨w,?_,?_⟩
  · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [star_trivial]
    change e 0 * w 0 + e 1 * w 1 = 0
    rw [hw,hw']
    ring
  · have H : ‖w‖^2 = 1 := by
      rw [Pyramid.plane_sq,hw,hw',neg_sq,add_comm,← Pyramid.plane_sq,he,one_pow]
    nlinarith [norm_nonneg w]

lemma strict_shadow (p : Pyramid) {e : Plane} (he : ‖e‖ = 1) :
    (∫ z in p.E, funW p z) < ∫ z in p.E, shadow p e z := by
  have h := cshadow p e
  have g := contW p
  apply sub_pos.mp
  rw [← integral_sub (h.continuousOn.integrableOn_compact p.compact)
    (g.continuousOn.integrableOn_compact p.compact)]
  apply pos p (h.fun_sub g)
  · intro z
    apply sub_nonneg.mpr
    have hu := real_inner_mul_inner_self_le z e
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,he,one_pow,mul_one,← pow_two] at hu
    have hi : (p.h * ⟪z,e⟫)^2 ≤ p.h^2*‖z‖^2 := by rw [mul_pow]; gcongr
    unfold shadow funW weight
    apply one_div_le_one_div_of_le (by positivity)
    gcongr
  · obtain ⟨w,hw,hp⟩ := orthog e he
    refine ⟨w,fun t ht => ?_⟩
    have hh := p.hp
    have hu : 0 < p.h^2*‖t • w‖^2 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
      positivity
    rw [shadow,real_inner_smul_left,hw,mul_zero,mul_zero,zero_pow (by decide : 2 ≠ 0)]
    have hi := (div_pos hu (show 0 < 1+p.h^2*‖t • w‖^2 by positivity)).trans_le
      (loss_bounds hu.le).1
    simpa [funW,loss,weight] using hi

theorem upper (p : Pyramid) {c : ℝ} (hc : 0 < c)
    (hcube : c^3 = ExtremumWinter.S p.X + p.X) :
    p.M < 8/(c+1/c)^3 := by
  obtain ⟨v,hv,hn⟩ := p.extreme
  let e := p.r • v
  have hr := p.rp
  have he : ‖e‖ = 1 := by
    unfold e
    rw [norm_smul,hn,Real.norm_eq_abs,abs_of_pos hr]
    field_simp
  have hi : ⟪v,e⟫ = 1/p.r := by
    unfold e
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,hn]
    field_simp <;> ring
  have hx : 0 < p.X := div_pos p.hp hr
  let H := 8/(c+1/c)^3
  have hu : (∫ z in p.E, shadow p e z) ≤ ∫ _ in p.E, H := by
    apply compare p hv (cshadow p e) continuous_const
    intro z _
    rw [radial_const]
    let a := -p.r*⟪z,e⟫
    apply le_trans _ (ExtremumWinter.maximum hx hc hcube a).2.1
    rw [← RayWinter.upper hx a]
    apply le_of_eq
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [shadow,ray]
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,hi]
    have eq : p.h*((1-t)*(1/p.r) + t*⟪z,e⟫) = p.X * (1-(1+a)*t) := by
      unfold a Pyramid.X
      have hp := p.hp
      field_simp
      ring_nf
    rw [eq]
  rw [setIntegral_const,smul_eq_mul] at hu
  apply (mul_lt_mul_iff_left₀ p.area_pos).mp
  rw [average,mul_comm H]
  exact (strict_shadow p he).trans_le hu

end ConeWinter
#print axioms ConeWinter.strict_shadow
#print axioms ConeWinter.upper
