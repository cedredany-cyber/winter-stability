module

public import WinterStability.FaceEndpoints
public import WinterStability.SectorWinter

@[expose] public section

noncomputable section
namespace FaceWinter
open MeasureTheory Set Real
open scoped Pointwise
set_option maxHeartbeats 1500000

/-- A marked polygon described by its consecutive dual edges. No angle or
area formula is assumed. The half-open arcs label the oriented directions. -/
structure Fan {ι : Type} (p : WinterLaw.Pyramid) (φ d u v : ι → ℝ)
    (σ : Equiv.Perm ι) (β : ℝ) : Prop where
  pos : ∀ i, 0<d i
  ordered : ∀ i, u i < v i
  join : ∀ i, edge (cos (φ i)) (sin (φ i)) (d i) (v i) =
      edge (cos (φ (σ i))) (sin (φ (σ i))) (d (σ i)) (u (σ i))
  sep : Pairwise fun i j =>
      Disjoint (arc (φ i) (d i) (u i) (v i)) (arc (φ j) (d j) (u j) (v j))
  cover : (⋃ i, arc (φ i) (d i) (u i) (v i)) = Set.Ioc β (β+2*Real.pi)
  vertices : ∀ i, !₂[p.h/d i*cos (φ i),p.h/d i*sin (φ i)] ∈ p.B
  ends : ∀ i, edge (cos (φ i)) (sin (φ i)) (d i) (v i) ∈ p.h • p.E

def byFaces {ι : Type} [Fintype ι] (p : WinterLaw.Pyramid) (φ d : ι → ℝ) (σ : Equiv.Perm ι) :=
  2*Real.pi - ∑ i, EuclideanGeometry.angle
      (base p.h (cos (φ i)) (sin (φ i)) (d i)) (apex p.h)
      (base p.h (cos (φ (σ i))) (sin (φ (σ i))) (d (σ i)))

theorem conversion {ι : Type} [Fintype ι] {p : WinterLaw.Pyramid} {φ d u v : ι → ℝ}
    {σ : Equiv.Perm ι} {β : ℝ} (fan : Fan p φ d u v σ β) :
    p.angularDefect = byFaces p φ d σ := by
  obtain ⟨turn,sides⟩ := from_endpoints φ d u v σ fan.pos fan.ordered fan.join p fan.vertices fan.ends
  obtain ⟨disj,cov⟩ := sectors φ d u v β fan.pos fan.sep fan.cover p fan.vertices sides
  let S := fun i => sector (cos (φ i)) (sin (φ i)) (d i) (u i) (v i)
  let f : Plane → ℝ := fun z => WinterLaw.weight (‖z‖^2)
  have hc : Continuous f := by unfold f WinterLaw.weight; fun_prop (disch := intros; positivity)
  have hi : IntegrableOn f (p.h • p.E) := hc.continuousOn.integrableOn_compact
    (p.compact.image (continuous_const.fun_smul continuous_id))
  have hs : ∀ i, S i ⊆ p.h • p.E := by
    intro i z hz
    have H : z ∈ ⋃ i, S i := mem_iUnion.mpr ⟨i,hz⟩
    change (⋃ i, S i) = _ at cov
    rw [cov] at H
    exact H.1
  have ha : (∫ z in ⋃ i, S i, f z) = ∑ i, ∫ z in S i, f z := by
    exact integral_iUnion_fintype (f:=f) (μ:=volume) (s:=S)
      (fun i => SectorWinter.measurable (Real.cos_sq_add_sin_sq (φ i)) (fan.pos i))
      disj (fun i => hi.mono_set (hs i))
  have heq : (⋃ i, S i) =ᵐ[volume] p.h • p.E := by
    change (⋃ i, S i) = _ at cov
    rw [cov]
    filter_upwards [show ∀ᵐ z : Plane ∂volume, z ≠ 0 from by
      rw [ae_iff]; simp] with z hz
    exact ⟨fun h => h.1, fun h => ⟨h,hz⟩⟩
  rw [Measure.restrict_congr_set heq] at ha
  have hn : p.angularDefect = ∫ z in p.h • p.E, f z := by
    rw [WinterLaw.Pyramid.angularDefect, WinterLaw.Pyramid.normalImage_eq, WinterLaw.upperArea,
      WinterLaw.Pyramid.slope_set]
    simp_rw [WinterLaw.north_density]
    rfl
  rw [hn,ha,byFaces,← fan_partition φ d u v σ β fan.pos (fun i => (fan.ordered i).le)
    fan.join turn fan.sep fan.cover p.hp]
  apply Finset.sum_congr rfl
  exact fun i _ => SectorWinter.integral (Real.cos_sq_add_sin_sq (φ i))
    (fan.pos i) (fan.ordered i).le
end FaceWinter
#print axioms FaceWinter.conversion
