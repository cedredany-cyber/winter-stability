module

public import WinterStability.WinterLaw

@[expose] public section

noncomputable section
open WinterLaw MeasureTheory Set Filter
open scoped Pointwise
namespace FixedWinter

private lemma mass (p : Pyramid) :
    p.M * p.A = ∫ z in p.E, weight (p.h^2 * ‖z‖^2) := by
  have ha := p.area_pos
  have hp := p.hp
  unfold Pyramid.M Pyramid.T
  field_simp <;> ring

/-- The area of the added region controls the change of mean.
    Compare the integrals of the kernel and of its complement separately. -/
theorem mean_change (p q : Pyramid) (hh : q.h = p.h) (hi : p.E ⊆ q.E) :
    |q.M - p.M| * q.A ≤ q.A - p.A := by
  have nonnegW (z : Plane) : 0 ≤ weight (q.h^2 * ‖z‖^2) := by
    unfold weight
    positivity
  have positive : 0 ≤ p.M := by
    apply (mul_le_mul_iff_left₀ p.area_pos).mp
    rw [zero_mul, mass, ← hh]
    exact integral_nonneg nonnegW
  have ha : p.A ≤ q.A := measureReal_mono hi q.compact.measure_lt_top.ne
  have hw : p.M * p.A ≤ q.M * q.A := by
    have hc : Continuous (fun z : Plane => weight (q.h^2 * ‖z‖^2)) := by
      unfold weight
      fun_prop (disch := intros; positivity)
    rw [mass, mass, ← hh]
    exact setIntegral_mono_set (hc.continuousOn.integrableOn_compact q.compact)
      (Eventually.of_forall nonnegW) (Eventually.of_forall (fun _ hz => hi hz))
  have hl : (1-p.M)*p.A ≤ (1-q.M)*q.A := by
    have eq : p.lossAt = q.lossAt := by unfold Pyramid.lossAt; rw [hh]
    rw [← p.integral_identity, ← q.integral_identity, eq]
    exact setIntegral_mono_set q.integrable (Eventually.of_forall q.nonneg)
      (Eventually.of_forall (fun _ hz => hi hz))
  rw [show |q.M - p.M| * q.A = |(q.M - p.M) * q.A| by
    rw [abs_mul, abs_of_pos q.area_pos], abs_le]
  constructor
  · linarith only [hw, mul_le_mul_of_nonneg_right p.M_le (sub_nonneg.mpr ha)]
  · linarith only [hl, mul_nonneg positive (sub_nonneg.mpr ha)]

/-- A common relative dilation tolerance suffices for every starting polar. -/
theorem close_mean (p : Pyramid) {δ : ℝ} (hd : 0 < δ) :
    ∃ t : ℝ, 1 < t ∧ ∀ q : Pyramid, q.h = p.h → p.E ⊆ q.E →
      q.E ⊆ (fun z : Plane => t • z) '' p.E → |q.M - p.M| < δ := by
  let t := Real.sqrt (1 + δ/2)
  have ht : 0 < t := by unfold t; positivity
  have hsq : t^2 = 1 + δ/2 := Real.sq_sqrt (by positivity)
  have hone : 1 < t := by
    by_contra! h
    linarith [pow_le_pow_left₀ ht.le h 2]
  refine ⟨t, hone, ?_⟩
  intro q hh hi ho
  have ha : p.A ≤ q.A := measureReal_mono hi q.compact.measure_lt_top.ne
  have hb : q.A ≤ t^2 * p.A := by
    have hc : IsCompact (t • p.E) := p.compact.image (continuous_const.fun_smul continuous_id)
    have h : q.A ≤ volume.real (t • p.E) := measureReal_mono ho hc.measure_lt_top.ne
    unfold Measure.real at h
    rw [Measure.addHaar_smul_of_nonneg volume ht.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)] at h
    simpa only [Plane, finrank_euclideanSpace, Fintype.card_fin, Pyramid.A, Measure.real] using h
  apply (mul_lt_mul_iff_left₀ q.area_pos).mp
  apply lt_of_le_of_lt (mean_change p q hh hi)
  rw [hsq] at hb
  linarith only [hb, mul_le_mul_of_nonneg_left ha hd.le, mul_pos hd p.area_pos]

end FixedWinter
#print axioms FixedWinter.mean_change
#print axioms FixedWinter.close_mean
