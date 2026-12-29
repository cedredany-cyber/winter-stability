module

public import WinterStability.CompareWinter
public import WinterStability.PolygonRadius

@[expose] public section

noncomputable section
set_option maxHeartbeats 1300000
open MeasureTheory Set Filter Topology WinterLaw
open scoped Pointwise RealInnerProductSpace
namespace ConeWinter

def floorW (x : ℝ) := 2/(Real.sqrt (1+x^2)*(1+Real.sqrt (1+x^2)))

lemma floor_strict {u v : ℝ} (hu : 0 ≤ u) (hv : u < v) : floorW v < floorW u := by
  have he : Real.sqrt (1+u^2) < Real.sqrt (1+v^2) :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hn := Real.sqrt_nonneg (1+u^2)
  unfold floorW
  apply div_lt_div_of_pos_left (by positivity) (by positivity)
  nlinarith

lemma floor_anti {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) : floorW v ≤ floorW u := by
  rcases hv.eq_or_lt with rfl|h
  · exact le_rfl
  · exact (floor_strict hu h).le

lemma radial_floor (p : Pyramid) (z : Plane) :
    radial 0 (funW p) z = floorW (p.h*‖z‖) := by
  unfold floorW radial
  rw [← RayWinter.lower (sq_nonneg _)]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only [funW,ray]
  rw [smul_zero,zero_add,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_pow]
  ring_nf

theorem lower_for (p : Pyramid) (long : ∃ y ∈ p.B, p.r < ‖y‖) :
    floorW p.X < p.M := by
  obtain ⟨y,hy,hy'⟩ := long
  obtain ⟨c,hr,hc⟩ := exists_between hy'
  have cp := p.rp.trans hr
  have yp := cp.trans hc
  have hp := p.hp
  have rp := p.rp
  let L := floorW p.X
  let δ := floorW (p.h/c) - L
  have dp : 0 < δ := sub_pos.mpr (floor_strict (by positivity)
    (div_lt_div_of_pos_left hp rp hr))
  let bump := fun z : Plane => δ * max 0 (⟪z,y⟫-c*‖z‖)
  have cb : Continuous bump := by unfold bump; fun_prop
  have posb : 0 < ∫ z in p.E, bump z := by
    apply pos p cb (fun z => mul_nonneg dp.le (le_max_left _ _))
    refine ⟨y,fun t ht => mul_pos dp (lt_max_of_lt_right ?_)⟩
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq,norm_smul,
      Real.norm_eq_abs,abs_of_pos ht]
    nlinarith [mul_pos (mul_pos ht yp) (sub_pos.mpr hc)]
  have central : (0 : Plane) ∈ p.E := by
    intro w _
    rw [inner_zero_left]
    exact zero_le_one
  have cmp : (∫ z in p.E, L + bump z) ≤ ∫ z in p.E, funW p z := by
    apply compare p central (continuous_const.fun_add cb) (contW p)
    intro z hz
    rw [radial_floor]
    apply radial_le _ _ (continuous_const.fun_add cb)
    intro t ht
    have hz0 : 0 ≤ p.h*‖z‖ := by positivity
    have hz1 : ⟪z,y⟫ ≤ 1 := hz y hy
    dsimp only [bump,ray]
    rw [smul_zero,zero_add,real_inner_smul_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    by_cases h : c*‖z‖ ≤ 1
    · have h1 : p.h*‖z‖ ≤ p.h/c := by
        rw [le_div_iff₀ cp]
        nlinarith
      have h2 : max 0 (t*⟪z,y⟫-c*(t*‖z‖)) ≤ 1 := by
        apply max_le zero_le_one
        have hn := mul_nonneg cp.le (mul_nonneg ht.1 (norm_nonneg z))
        nlinarith [mul_le_mul_of_nonneg_left hz1 ht.1,ht.2]
      apply le_trans _ (floor_anti hz0 h1)
      calc
        _ ≤ L + δ * 1 := add_le_add_right (mul_le_mul_of_nonneg_left h2 dp.le) _
        _ = _ := by unfold δ; ring
    · have hn : t*⟪z,y⟫-c*(t*‖z‖) ≤ 0 := by
        nlinarith [mul_le_mul_of_nonneg_left (hz1.trans (not_le.mp h).le) ht.1]
      rw [max_eq_left hn,mul_zero,add_zero]
      exact floor_anti hz0 ((mul_le_mul_of_nonneg_left (p.radius hz) hp.le).trans_eq
        (by unfold Pyramid.X; ring))
  rw [integral_add (continuous_const.continuousOn.integrableOn_compact p.compact)
    (cb.continuousOn.integrableOn_compact p.compact),setIntegral_const,smul_eq_mul,← average] at cmp
  change L < p.M
  apply (mul_lt_mul_iff_left₀ p.area_pos).mp
  change p.A * L + _ ≤ _ at cmp
  linarith

theorem lower {ι : Type} [Fintype ι] [Nonempty ι] (g : Polygon ι) :
    floorW g.toPyramid.X < g.toPyramid.M := lower_for _ g.long_vector
end ConeWinter
#print axioms ConeWinter.lower_for
#print axioms ConeWinter.floor_strict
#print axioms ConeWinter.radial_floor
#print axioms ConeWinter.lower
