module

public import WinterStability.WinterArea
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

/- A fixed parametrization of the upper hemisphere, independent of the pyramid.
The surface area functional uses the norm of the cross product of the
two partial derivatives, measured with ordinary Euclidean coordinates.
It is applied here to the compact set of supporting normals of the apex. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Pointwise
namespace WinterLaw
def north (v : Plane) : Plane × ℝ :=
  let c := (Real.sqrt (1 + ‖v‖^2))⁻¹
  (c • v,c)

def northCoord (a b : ℝ) : ChartWinter.Triple :=
  Pyramid.coords (north !₂[a,b])

def surfaceDensity (v : Plane) : ℝ :=
  Real.sqrt (ChartWinter.normSq (ChartWinter.cross
    (deriv (fun a => northCoord a (v 1)) (v 0))
    (deriv (fun b => northCoord (v 0) b) (v 1))))

def upperArea (N : Set (Plane × ℝ)) : ℝ :=
  ∫ v in north ⁻¹' N, surfaceDensity v

lemma north_link (a b : ℝ) : northCoord a b = ChartWinter.chart 1 a b := by
  let k := (Real.sqrt (1 + ‖(!₂[a,b] : Plane)‖^2))⁻¹
  change (k*a, k*b, k) = _
  have eq : k = ChartWinter.scale 1 a b := by
    unfold k ChartWinter.scale ChartWinter.sq
    rw [Pyramid.plane_sq,one_pow,one_mul]
    rfl
  rw [eq]
  simp only [ChartWinter.chart, one_mul, Prod.mk.injEq]
  exact ⟨mul_comm _ _,mul_comm _ _,trivial⟩

lemma north_density (v : Plane) : surfaceDensity v = weight (‖v‖^2) := by
  unfold surfaceDensity
  simp only [north_link]
  rw [Pyramid.plane_sq]
  simpa only [one_pow, one_mul, weight] using! ChartWinter.jacobian 1 (v 0) (v 1)

namespace Pyramid
variable (p : Pyramid)
theorem north_chart (u : Plane) : north (p.h • u) = p.chart u := by
  unfold north chart den
  rw [norm_smul, Real.norm_eq_abs,abs_of_pos p.hp,mul_pow]
  simp only [smul_smul,one_div, div_eq_mul_inv,one_mul,mul_comm p.h]

theorem slope_set : north ⁻¹' p.normals = p.h • p.E := by
  ext v
  constructor
  · intro hv
    have hu : p.h • (p.h⁻¹ • v) = v := smul_inv_smul₀ p.hp.ne' v
    refine ⟨p.h⁻¹ • v, (p.chart_mem_iff _).mp ?_,hu⟩
    rw [← north_chart,hu]
    exact hv
  · rintro ⟨u,hu,rfl⟩
    change north (p.h • u) ∈ p.normals
    rw [north_chart,chart_mem_iff]
    exact hu

theorem upper_identity : upperArea p.normals = p.defect := by
  rw [area_identity]
  unfold upperArea T
  rw [slope_set]
  have hc := Measure.setIntegral_comp_smul_of_pos (volume : Measure Plane) surfaceDensity p.E p.hp
  have hh := p.hp
  have e (u : Plane) : surfaceDensity (p.h • u) = weight (p.h^2*‖u‖^2) := by
    rw [north_density, norm_smul,Real.norm_eq_abs,abs_of_pos hh,mul_pow]
  simp only [e, smul_eq_mul, finrank_euclideanSpace, Fintype.card_fin] at hc
  rw [hc, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hh.ne'), one_mul]

theorem main_relative (s : ℕ → Pyramid) :
    Tendsto (fun n => upperArea (s n).normals / ((s n).A * (s n).h^2)) atTop (𝓝 1) ↔
    Tendsto (fun n => (s n).h / Metric.infDist (0 : Plane) (frontier (s n).B)) atTop (𝓝 0) := by
  simp only [upper_identity]
  exact defect_law s

theorem main_absolute (s : ℕ → Pyramid)
    (lim : Tendsto (fun n => (s n).h) atTop (𝓝 0))
    {D : ℝ} (hD : 0 < D) (diam : ∀ n, Metric.diam (s n).B ≤ D) :
    ((fun n => (s n).A * (s n).h^2 - upperArea (s n).normals) =O[atTop]
      (fun n => (s n).h^4)) ↔
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ Metric.infDist (0 : Plane) (frontier (s n).B)) := by
  simp only [upper_identity]
  exact absolute_law s lim hD diam

theorem main_bounds :
    (p.h/p.edgeDistance)^2 / (16*(4+(p.h/p.edgeDistance)^2)) ≤
        1 - upperArea p.normals/(p.A*p.h^2) ∧
    1 - upperArea p.normals/(p.A*p.h^2) ≤ 3*(p.h/p.edgeDistance)^2/2 := by
  rw [upper_identity]
  exact p.quantitative

end Pyramid

theorem polygon_relative {ι : ℕ → Type} [∀ n, Fintype (ι n)] [∀ n, Nonempty (ι n)]
    (g : ∀ n, Polygon (ι n)) :
    Tendsto (fun n => upperArea (g n).toPyramid.normals /
      ((g n).toPyramid.A * (g n).h^2)) atTop (𝓝 1) ↔
    Tendsto (fun n => (g n).h / Metric.infDist (0 : Plane) (frontier (g n).toPyramid.B))
      atTop (𝓝 0) :=
  Pyramid.main_relative (fun n => (g n).toPyramid)

theorem polygon_absolute {ι : ℕ → Type} [∀ n, Fintype (ι n)] [∀ n, Nonempty (ι n)]
    (g : ∀ n, Polygon (ι n))
    (lim : Tendsto (fun n => (g n).h) atTop (𝓝 0)) {D : ℝ} (hD : 0 < D)
    (diam : ∀ n, Metric.diam (g n).toPyramid.B ≤ D) :
    ((fun n => (g n).toPyramid.A * (g n).h^2 - upperArea (g n).toPyramid.normals)
      =O[atTop] (fun n => (g n).h^4)) ↔
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ Metric.infDist (0 : Plane)
      (frontier (g n).toPyramid.B)) :=
  Pyramid.main_absolute (fun n => (g n).toPyramid) lim hD diam

end WinterLaw
#print axioms WinterLaw.polygon_absolute
#print axioms WinterLaw.north_density
#print axioms WinterLaw.Pyramid.slope_set
#print axioms WinterLaw.Pyramid.upper_identity
#print axioms WinterLaw.Pyramid.main_relative
#print axioms WinterLaw.Pyramid.main_absolute
#print axioms WinterLaw.Pyramid.main_bounds
#print axioms WinterLaw.polygon_relative
