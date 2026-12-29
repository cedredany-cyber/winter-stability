module

public import WinterStability.WinterBase
public import WinterStability.DiskWinter

@[expose] public section

noncomputable section
open WinterLaw MeasureTheory Set Filter Topology
set_option maxHeartbeats 900000
namespace SharpExamples

theorem polygon_net {x b : ℝ} (hx : 0 < x) (hb : 0 < b) (hb' : b < 1) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (g : Polygon ι),
      g.h = x ∧ g.toPyramid.r = 1 ∧ Metric.closedBall (0:Plane) b ⊆ g.toPyramid.E := by
  let S := Metric.sphere (0:Plane) 1
  let U := fun w : Plane => {z : Plane | b < @inner ℝ Plane _ w z}
  have op : ∀ w ∈ S, IsOpen (U w) := fun _ _ =>
    isOpen_lt continuous_const (continuous_const.inner continuous_id)
  have covers : S ⊆ ⋃ w ∈ S, U w := by
    intro z hz
    refine mem_iUnion₂.mpr ⟨z,hz,?_⟩
    change b < @inner ℝ Plane _ z z
    have hn : ‖z‖ = 1 := by simpa [S,Metric.mem_sphere] using hz
    rw [real_inner_self_eq_norm_sq,hn,one_pow]
    exact hb'
  obtain ⟨s,hs,hf,hu⟩ := (isCompact_sphere (0:Plane) 1).elim_finite_subcover_image op covers
  have bound : ∀ z : Plane, (∀ i : s, @inner ℝ Plane _ (i:Plane) z ≤ 1) → ‖z‖ ≤ 1/b := by
    intro z hz
    by_cases hz' : z = 0
    · simp [hz',hb.le]
    have hn := norm_pos_iff.mpr hz'
    have hm : (1/‖z‖) • z ∈ S := by
      rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
        abs_of_pos (by positivity),div_mul_cancel₀ _ hn.ne']
    obtain ⟨w,hw,hg⟩ := mem_iUnion₂.mp (hu hm)
    change b < @inner ℝ Plane _ w ((1/‖z‖) • z) at hg
    rw [real_inner_smul_right,one_div, inv_mul_eq_div, lt_div_iff₀ hn] at hg
    apply (le_div_iff₀ hb).mpr
    linarith [hz ⟨w,hw⟩]
  have hne : Nonempty s := by
    obtain ⟨z,hz⟩ := (show S.Nonempty from NormedSpace.sphere_nonempty.mpr zero_le_one)
    obtain ⟨w,hw,_⟩ := mem_iUnion₂.mp (hu hz)
    exact ⟨⟨w,hw⟩⟩
  letI fi : Fintype s := hf.fintype
  let g : Polygon s := {
    normal := fun i => i.val
    offset := fun _ => 1
    unit := fun i => by simpa [S,Metric.mem_sphere] using hs i.property
    positive := fun _ => one_pos
    bounded := by
      apply (Metric.isBounded_closedBall (x := (0:Plane)) (r := 1/b)).subset
      intro z hz
      rw [Metric.mem_closedBall,dist_zero_right]
      exact bound z hz
    h := x
    hp := hx }
  refine ⟨s,fi,hne,g,rfl,rfl,?_⟩
  have incl := g.toPyramid.subset_disk (one_div_pos.mpr hb) bound
  simpa only [one_div,inv_inv] using incl

theorem lower_polygon {x δ : ℝ} (hx : 0 < x) (hd : 0 < δ) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (g : Polygon ι),
      g.h = x ∧ g.toPyramid.r = 1 ∧
      g.toPyramid.M < 2/(Real.sqrt (1+x^2)*(1+Real.sqrt (1+x^2))) + δ := by
  let L := 2/(Real.sqrt (1+x^2)*(1+Real.sqrt (1+x^2)))
  have hL : 0 < L := by unfold L; positivity
  let b := Real.sqrt ((L+δ/2)/(L+δ))
  have hb : 0 < b := by unfold b; positivity
  have hb2 : b^2 = (L+δ/2)/(L+δ) := Real.sq_sqrt (by positivity)
  have hb' : b < 1 := by
    have ht : b^2 < 1 := by rw [hb2]; exact (div_lt_one (by positivity)).mpr (by linarith)
    nlinarith
  obtain ⟨ι,fi,ne,g,hg,hr,hin⟩ := polygon_net hx hb hb'
  refine ⟨ι,fi,ne,g,hg,hr,?_⟩
  let p := g.toPyramid
  let D := Metric.closedBall (0:Plane) 1
  have hp : p.h = x := hg
  have hout : p.E ⊆ D := by
    intro z hz
    rw [Metric.mem_closedBall,dist_zero_right]
    simpa [show p.r = 1 from hr] using p.radius hz
  have hA := p.area_pos
  have hD : 0 < volume.real D :=
    hA.trans_le (measureReal_mono hout (isCompact_closedBall _ _).measure_lt_top.ne)
  have hB : b^2 * volume.real D ≤ p.A := by
    have h := measureReal_mono (μ := volume) hin p.compact.measure_lt_top.ne
    rw [Measure.addHaar_real_closedBall' volume _ hb.le] at h
    simpa only [Plane,finrank_euclideanSpace,Fintype.card_fin] using! h
  have hc : Continuous (fun z : Plane => weight (x^2*‖z‖^2)) := by
    unfold weight
    fun_prop (disch := intros; positivity)
  have hf : IntegrableOn (fun z : Plane => weight (x^2*‖z‖^2)) D :=
    hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hm := setIntegral_mono_set hf
    (Filter.Eventually.of_forall (fun z => show 0 ≤ weight (x^2*‖z‖^2) by unfold weight; positivity))
    (Filter.Eventually.of_forall (fun z => show z ∈ p.E → z ∈ D from fun hz => hout hz))
  change (∫ z in p.E, weight (x^2*‖z‖^2)) ≤ (∫ z in Metric.closedBall (0:Plane) 1,
    weight (x^2*‖z‖^2)) at hm
  rw [DiskWinter.disk] at hm
  have hs : (∫ z in p.E, weight (x^2*‖z‖^2)) < (L+δ)*p.A := by
    apply lt_of_le_of_lt hm
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hB (show 0 ≤ L+δ by positivity))
    change volume.real D * L < (L+δ) * (b^2 * volume.real D)
    rw [← mul_assoc,hb2,mul_div_cancel₀ _ (by positivity : L+δ ≠ 0)]
    nlinarith
  change p.M < L+δ
  rw [Pyramid.M,Pyramid.T,hp]
  apply (div_lt_iff₀ (by positivity)).mpr
  convert mul_lt_mul_of_pos_left hs (by positivity : 0 < x^2) using 1
  ring

end SharpExamples
#print axioms SharpExamples.polygon_net
#print axioms SharpExamples.lower_polygon
