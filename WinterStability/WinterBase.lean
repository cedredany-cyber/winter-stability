module

public import WinterStability.WinterLaw
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.Asymptotics.Defs

@[expose] public section

noncomputable section
open Set Filter Topology
namespace WinterLaw
namespace Pyramid
variable (p : Pyramid)

lemma center : (0 : Plane) ∈ p.B :=
  p.disk (Metric.mem_closedBall_self p.rp.le)

/-- Distance to the frontier. -/
theorem radius_eq : p.r = Metric.infDist (0 : Plane) (frontier p.B) := by
  obtain ⟨n,hn,hs⟩ := p.support
  have hr := p.rp
  have normr : ‖p.r • n‖ = p.r := by
    rw [norm_smul,hn,mul_one,Real.norm_eq_abs,abs_of_pos hr]
  have hx : p.r • n ∈ p.B := p.disk (by simp [Metric.mem_closedBall, normr])
  have hy : p.r • n ∉ interior p.B := by
    intro hy
    obtain ⟨δ,hd,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
    have hz : (p.r + δ/2) • n ∈ Metric.ball (p.r • n) δ := by
      rw [Metric.mem_ball, dist_eq_norm, ← sub_smul, add_sub_cancel_left,
        norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    have hc := hs _ (hball hz)
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hn] at hc
    linarith
  have hfr : p.r • n ∈ frontier p.B := ⟨subset_closure hx, hy⟩
  apply le_antisymm
  · rw [Metric.le_infDist ⟨_,hfr⟩]
    intro u hu
    by_contra! h
    have b : u ∈ Metric.ball (0 : Plane) p.r := by
      rw [Metric.mem_ball, dist_comm]; exact h
    have inside : Metric.ball (0 : Plane) p.r ⊆ interior p.B :=
      interior_maximal (Metric.ball_subset_closedBall.trans p.disk) Metric.isOpen_ball
    exact hu.2 (inside b)
  · simpa [normr] using Metric.infDist_le_dist_of_mem (x := (0 : Plane)) hfr

lemma gap_nonneg : 0 ≤ p.gap := by
  have hA := p.area_pos
  apply le_trans _ p.gap_bounds.1
  positivity

theorem fourthOrder (s : ℕ → Pyramid) (lim : Tendsto (fun n => (s n).h) atTop (𝓝 0))
    {D : ℝ} (hD : 0 < D) (diam : ∀ n, Metric.diam (s n).B ≤ D) :
    ((fun n => (s n).gap) =O[atTop] (fun n => (s n).h^4)) ↔
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ Metric.infDist (0 : Plane) (frontier (s n).B)) := by
  have normD : ∀ n z, z ∈ (s n).B → ‖z‖ ≤ D := by
    intro n z hz
    simpa only [dist_zero_right] using
      (Metric.dist_le_diam_of_mem (s n).bounded hz (s n).center).trans (diam n)
  rw [Asymptotics.isBigO_iff']
  have hpos (n : ℕ) : |(s n).h^4| = (s n).h^4 := abs_of_nonneg (by positivity)
  simp only [← radius_eq, Real.norm_eq_abs, abs_of_nonneg (gap_nonneg _), hpos]
  exact absolute s lim hD normD

end Pyramid

/-- Bounded polygon given by finitely many closed halfplanes.
The offsets are measured from the marked interior point (the origin). -/
structure Polygon (ι : Type) where
  normal : ι → Plane
  offset : ι → ℝ
  unit : ∀ i, ‖normal i‖ = 1
  positive : ∀ i, 0 < offset i
  bounded : Bornology.IsBounded {z : Plane | ∀ i, @inner ℝ Plane _ (normal i) z ≤ offset i}
  h : ℝ
  hp : 0 < h

namespace Polygon
variable {ι : Type} [Fintype ι] [Nonempty ι] (g : Polygon ι)
def near : ι := (Finset.exists_min_image Finset.univ g.offset Finset.univ_nonempty).choose
lemma minimal (i : ι) : g.offset g.near ≤ g.offset i :=
  (Finset.exists_min_image Finset.univ g.offset Finset.univ_nonempty).choose_spec.2 i
    (Finset.mem_univ _)

def toPyramid : Pyramid where
  B := {z : Plane | ∀ i, @inner ℝ Plane _ (g.normal i) z ≤ g.offset i}
  h := g.h
  hp := g.hp
  r := g.offset g.near
  rp := g.positive g.near
  bounded := g.bounded
  disk := by
    intro z hz i
    have h : ‖z‖ ≤ g.offset g.near := by simpa [Metric.mem_closedBall] using hz
    apply (real_inner_le_norm _ _).trans
    rw [g.unit, one_mul]
    exact h.trans (g.minimal i)
  support := ⟨g.normal g.near,g.unit g.near,fun _ hz => hz g.near⟩
end Polygon
end WinterLaw
#print axioms WinterLaw.Pyramid.radius_eq
#print axioms WinterLaw.Pyramid.fourthOrder
#print axioms WinterLaw.Polygon.toPyramid
