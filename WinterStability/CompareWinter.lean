module

public import WinterStability.ConeWinter
public import WinterStability.RayWinter

@[expose] public section

noncomputable section
set_option maxHeartbeats 1300000
open MeasureTheory Set Filter Topology WinterLaw
open scoped Pointwise
namespace ConeWinter

lemma radial_const (v z : Plane) (c : ℝ) : radial v (fun _ => c) z = c := by
  have hh := RayWinter.lower (le_refl (0:ℝ))
  have hi : (∫ t in (0:ℝ)..1, 2*t) = 1 := by
    norm_num [weight] at hh
    exact hh
  unfold radial
  rw [intervalIntegral.integral_mul_const,hi,one_mul]

lemma radial_sub (v z : Plane) {f g : Plane → ℝ} (hf : Continuous f) (hg : Continuous g) :
    radial v (fun x => f x - g x) z = radial v f z - radial v g z := by
  unfold radial
  simp_rw [mul_sub]
  apply intervalIntegral.integral_sub <;> apply Continuous.intervalIntegrable <;> unfold ray <;> fun_prop

lemma radial_le (v z : Plane) {f : Plane → ℝ} (hf : Continuous f) (b : ℝ)
    (h : ∀ t ∈ Icc (0:ℝ) 1, f (ray v z t) ≤ b) : radial v f z ≤ b := by
  apply le_trans _ (radial_const v z b).le
  apply intervalIntegral.integral_mono_on zero_le_one
  · apply Continuous.intervalIntegrable; unfold ray; fun_prop
  · apply Continuous.intervalIntegrable; fun_prop
  · intro t ht
    exact mul_le_mul_of_nonneg_left (h t ht) (mul_nonneg (by norm_num) ht.1)

lemma stay (p : Pyramid) {v : Plane} (hv : v ∈ p.E) :
    ∀ z ∈ p.E, ∀ t ∈ Icc (0:ℝ) 1, ray v z t ∈ p.E := by
  intro z hz t ht y hy
  rw [ray,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  nlinarith [mul_le_mul_of_nonneg_left (hv y hy) (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left (hz y hy) ht.1]

def funW (p : Pyramid) (z : Plane) := weight (p.h^2*‖z‖^2)
lemma contW (p : Pyramid) : Continuous (funW p) := by
  unfold funW weight
  fun_prop (disch := intros; positivity)

lemma average (p : Pyramid) : p.M * p.A = ∫ z in p.E, funW p z := by
  have a := p.area_pos
  have b := p.hp
  unfold Pyramid.M Pyramid.T funW
  field_simp

lemma compare (p : Pyramid) {v : Plane} (hv : v ∈ p.E)
    {f g : Plane → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ z ∈ p.E, radial v f z ≤ radial v g z) :
    (∫ z in p.E, f z) ≤ ∫ z in p.E, g z := by
  have hn := transfer p.compact (stay p hv) (hg.fun_sub hf)
    (fun z hz => by rw [radial_sub v z hg hf]; exact sub_nonneg.mpr (h z hz))
  rw [integral_sub (hg.continuousOn.integrableOn_compact p.compact)
    (hf.continuousOn.integrableOn_compact p.compact)] at hn
  exact sub_nonneg.mp hn

lemma pos (p : Pyramid) {f : Plane → ℝ} (hf : Continuous f) (hn : ∀ z, 0 ≤ f z)
    (hex : ∃ w : Plane, ∀ t : ℝ, 0 < t → 0 < f (t • w)) :
    0 < ∫ z in p.E, f z := by
  obtain ⟨w,hw⟩ := hex
  obtain ⟨D,hD,hb⟩ := p.bounded.exists_pos_norm_le
  have hd := one_div_pos.mpr hD
  have hpos : 0 < ‖w‖ + 1 := by positivity
  let t := (1/D)/(‖w‖+1)
  have ht := div_pos hd hpos
  have hs : t • w ∈ Metric.ball (0 : Plane) (1/D) := by
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    exact (mul_lt_mul_of_pos_left (show ‖w‖ < ‖w‖+1 by linarith) ht).trans_eq
      (div_mul_cancel₀ _ hpos.ne')
  have ho := (isOpen_lt continuous_const hf (f:=fun _ => (0:ℝ))).inter
    (Metric.isOpen_ball (x := (0:Plane)) (ε:=1/D))
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hn)
    (hf.continuousOn.integrableOn_compact p.compact)]
  apply (ho.measure_pos volume ⟨t • w,hw t ht,hs⟩).trans_le
  exact measure_mono (fun z hz => ⟨(show 0 < f z from hz.1).ne',
    p.subset_disk hD hb (Metric.ball_subset_closedBall hz.2)⟩)

end ConeWinter
#print axioms ConeWinter.compare
#print axioms ConeWinter.pos
