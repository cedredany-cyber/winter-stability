module

public import WinterStability.WinterBase
public import WinterStability.Normals
public import WinterStability.ChartWinter

@[expose] public section

/- Angle defect in the normal-area convention.
   Coordinates on the unit sphere are ordinary Euclidean coordinates.
   The surface area of the normal image is defined by its parametric
   area integral. No relation to a sum of face angles is assumed. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace WinterLaw.Pyramid
variable (p : Pyramid)

lemma plane_sq (u : Plane) : ‖u‖^2 = (u 0)^2 + (u 1)^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Fin.sum_univ_two,Real.norm_eq_abs]

def coords (w : Plane × ℝ) : ChartWinter.Triple := (w.1 0, w.1 1, w.2)
def parametrization (a b : ℝ) := coords (p.chart !₂[a,b])

lemma link (a b : ℝ) :
    p.parametrization a b = ChartWinter.chart p.h a b := by
  change (p.h / p.den !₂[a,b] * a, p.h / p.den !₂[a,b] * b, 1 / p.den !₂[a,b]) = _
  have hd : p.den !₂[a,b] = Real.sqrt (ChartWinter.sq p.h a b) := by
    unfold den
    rw [plane_sq]
    rfl
  rw [hd]
  simp only [ChartWinter.chart, ChartWinter.scale, Prod.mk.injEq]
  constructor
  · ring
  · constructor <;> ring

/-- Jacobian computed from the actual two partial derivatives. -/
def density (u : Plane) : ℝ :=
  Real.sqrt (ChartWinter.normSq (ChartWinter.cross
    (deriv (fun a => p.parametrization a (u 1)) (u 0))
    (deriv (fun b => p.parametrization (u 0) b) (u 1))))

/-- Spherical area of the set of supporting unit normals at the apex. -/
def defect : ℝ := ∫ u in p.chart ⁻¹' p.normals, p.density u

theorem surface_element (u : Plane) :
    p.density u = p.h^2 * weight (p.h^2 * ‖u‖^2) := by
  unfold density
  simp only [link]
  rw [plane_sq]
  exact ChartWinter.jacobian p.h (u 0) (u 1)

lemma domain_eq : p.chart ⁻¹' p.normals = p.E := by
  ext u
  exact p.chart_mem_iff u

theorem area_finite : IntegrableOn p.density (p.chart ⁻¹' p.normals) := by
  rw [domain_eq]
  have hc : Continuous p.density := by
    simp_rw [show p.density = fun u => p.h^2 * weight (p.h^2*‖u‖^2) from
      funext p.surface_element]
    unfold weight
    fun_prop (disch := intros; positivity)
  exact hc.continuousOn.integrableOn_compact p.compact

theorem area_identity : p.defect = p.T := by
  unfold defect T
  rw [domain_eq]
  simp_rw [surface_element]
  rw [integral_const_mul]

def edgeDistance := Metric.infDist (0 : Plane) (frontier p.B)

theorem quantitative :
    (p.h/p.edgeDistance)^2 / (16*(4+(p.h/p.edgeDistance)^2)) ≤
        1 - p.defect/(p.A*p.h^2) ∧
    1 - p.defect/(p.A*p.h^2) ≤ 3*(p.h/p.edgeDistance)^2/2 := by
  unfold edgeDistance
  rw [area_identity, ← radius_eq]
  exact p.bounds

theorem defect_law (s : ℕ → Pyramid) :
    Tendsto (fun n => (s n).defect / ((s n).A * (s n).h^2)) atTop (𝓝 1) ↔
    Tendsto (fun n => (s n).h / (s n).edgeDistance) atTop (𝓝 0) := by
  simp only [edgeDistance, area_identity, ← radius_eq]
  exact relative s

theorem absolute_law (s : ℕ → Pyramid)
    (lim : Tendsto (fun n => (s n).h) atTop (𝓝 0))
    {D : ℝ} (hD : 0 < D) (diam : ∀ n, Metric.diam (s n).B ≤ D) :
    ((fun n => (s n).A * (s n).h^2 - (s n).defect) =O[atTop]
      (fun n => (s n).h^4)) ↔
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ (s n).edgeDistance) := by
  simp only [area_identity]
  exact fourthOrder s lim hD diam

theorem normal_area_and_laws (s : ℕ → Pyramid)
    (lim : Tendsto (fun n => (s n).h) atTop (𝓝 0))
    {D : ℝ} (hD : 0 < D) (diam : ∀ n, Metric.diam (s n).B ≤ D) :
    (∀ n, BijOn (s n).chart (s n).E (s n).normals ∧
      IntegrableOn (s n).density ((s n).chart ⁻¹' (s n).normals) ∧
      (s n).defect = (s n).T) ∧
    (Tendsto (fun n => (s n).defect / ((s n).A * (s n).h^2)) atTop (𝓝 1) ↔
      Tendsto (fun n => (s n).h / (s n).edgeDistance) atTop (𝓝 0)) ∧
    (((fun n => (s n).A * (s n).h^2 - (s n).defect) =O[atTop]
      (fun n => (s n).h^4)) ↔
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ (s n).edgeDistance)) :=
  ⟨fun n => ⟨(s n).chart_bijOn, (s n).area_finite, (s n).area_identity⟩,
    defect_law s, absolute_law s lim hD diam⟩

end WinterLaw.Pyramid
#print axioms WinterLaw.Pyramid.link
#print axioms WinterLaw.Pyramid.surface_element
#print axioms WinterLaw.Pyramid.area_finite
#print axioms WinterLaw.Pyramid.area_identity
#print axioms WinterLaw.Pyramid.quantitative
#print axioms WinterLaw.Pyramid.defect_law
#print axioms WinterLaw.Pyramid.absolute_law
#print axioms WinterLaw.Pyramid.normal_area_and_laws
