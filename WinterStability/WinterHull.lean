module

public import WinterStability.SolidAngle
public import Mathlib.Analysis.Convex.Hull

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Pointwise

namespace WinterLaw.Pyramid
variable (p : Pyramid)
abbrev Space := Plane × ℝ
def apex : Space := (0,p.h)
def ground (z : Plane) : Space := (z,0)
def body : Set Space := convexHull ℝ (insert p.apex (ground '' p.B))
def dot (w a : Space) : ℝ := @inner ℝ Plane _ w.1 a.1 + w.2*a.2

/-- All supporting unit vectors of the actual convex hull at the apex. -/
def normalImage : Set Space :=
  {w | ‖w.1‖^2 + w.2^2 = 1 ∧ ∀ z ∈ p.body, dot w z ≤ dot w p.apex}

lemma support_halfspace (w : Space) :
    Convex ℝ {z : Space | dot w z ≤ dot w p.apex} := by
  intro u hu v hv a b ha hb hab
  change dot w u ≤ dot w p.apex at hu
  change dot w v ≤ dot w p.apex at hv
  change dot w (a • u + b • v) ≤ dot w p.apex
  have eq : dot w (a • u + b • v) = a*dot w u + b*dot w v := by
    change @inner ℝ Plane _ w.1 (a • u.1 + b • v.1) +
      w.2*(a*u.2 + b*v.2) = _
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    unfold dot
    ring
  rw [eq]
  calc
    _ ≤ a*dot w p.apex + b*dot w p.apex :=
      add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
    _ = _ := by rw [← add_mul,hab,one_mul]

theorem normalImage_eq : p.normalImage = p.normals := by
  ext w
  constructor
  · intro h
    refine ⟨h.1,fun z hz => ?_⟩
    have hg : ground z ∈ p.body :=
      subset_convexHull ℝ _ (Set.mem_insert_of_mem _ ⟨z,hz,rfl⟩)
    simpa [dot,ground,apex,mul_comm] using h.2 _ hg
  · intro h
    refine ⟨h.1,?_⟩
    have hs : insert p.apex (ground '' p.B) ⊆ {z : Space | dot w z ≤ dot w p.apex} := by
      intro z hz
      rcases hz with h'|⟨b,hb,rfl⟩
      · rw [h']; exact le_refl (dot w p.apex)
      · simpa [dot,ground,apex,mul_comm] using h.2 b hb
    exact fun _ hz => convexHull_min hs (p.support_halfspace w) hz

theorem cover : BijOn north (p.h • p.E) p.normalImage := by
  rw [p.normalImage_eq]
  have hi := p.chart_bijOn
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨u,hu,rfl⟩
    rw [p.north_chart]
    exact hi.1 hu
  · rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ h
    rw [p.north_chart,p.north_chart] at h
    rw [hi.2.1 hu hv h]
  · intro w hw
    obtain ⟨u,hu,he⟩ := hi.2.2 hw
    exact ⟨p.h • u,⟨u,hu,rfl⟩,(p.north_chart u).trans he⟩

theorem finite_area : IntegrableOn surfaceDensity (north ⁻¹' p.normalImage) := by
  rw [normalImage_eq,slope_set]
  have hc : IsCompact (p.h • p.E) := p.compact.image (continuous_const.fun_smul continuous_id)
  have he : Continuous surfaceDensity := by
    rw [show surfaceDensity = fun z => weight (‖z‖^2) from funext north_density]
    unfold weight
    fun_prop (disch := intros; positivity)
  exact he.continuousOn.integrableOn_compact hc

/-- Angular defect in the normal-area convention. -/
def angularDefect := upperArea p.normalImage

theorem angular_integral :
    p.angularDefect = p.h^2 * ∫ u in p.E, weight (p.h^2 * ‖u‖^2) := by
  rw [angularDefect,normalImage_eq,upper_identity,area_identity]
  rfl

theorem relative_iff (s : ℕ → Pyramid) :
    Tendsto (fun n => (s n).angularDefect / ((s n).A * (s n).h^2)) atTop (𝓝 1) ↔
    Tendsto (fun n => (s n).h / Metric.infDist (0 : Plane) (frontier (s n).B)) atTop (𝓝 0) := by
  simp only [angularDefect, normalImage_eq]
  exact main_relative s

theorem absolute_iff (s : ℕ → Pyramid)
    (lim : Tendsto (fun n => (s n).h) atTop (𝓝 0))
    {D : ℝ} (hD : 0 < D) (diam : ∀ n, Metric.diam (s n).B ≤ D) :
    ((fun n => (s n).A * (s n).h^2 - (s n).angularDefect) =O[atTop]
      (fun n => (s n).h^4)) ↔
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ Metric.infDist (0 : Plane) (frontier (s n).B)) := by
  simp only [angularDefect, normalImage_eq]
  exact main_absolute s lim hD diam
end WinterLaw.Pyramid
#print axioms WinterLaw.Pyramid.normalImage_eq
#print axioms WinterLaw.Pyramid.cover
#print axioms WinterLaw.Pyramid.finite_area
#print axioms WinterLaw.Pyramid.angular_integral
#print axioms WinterLaw.Pyramid.relative_iff
#print axioms WinterLaw.Pyramid.absolute_iff
