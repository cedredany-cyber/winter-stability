module

public import WinterStability.SharpExamples
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

noncomputable section
open WinterLaw MeasureTheory Set Filter Topology
set_option maxHeartbeats 900000
namespace SharpExamples

def toPlane : (ℝ × ℝ) ≃ᵐ Plane :=
  (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

lemma toPlane_pres : MeasurePreserving toPlane (volume.prod volume) volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm.comp
    (volume_preserving_finTwoArrow ℝ).symm

theorem slice_formula {a e : ℝ} (ha : 0 < a) (he : 0 < e) (f : ℝ → ℝ)
    (hf : Continuous f) :
    (∫ z in tri a e, f (z 0)) = (1+a)*e *
      ∫ t in (0:ℝ)..1, 2*t*f (1-(1+a)*t) := by
  let upper := fun u : ℝ => e*(1-u)/(1+a)
  have hc : Continuous (fun z : Plane => f (z 0)) := by fun_prop
  have hb : IsCompact (tri a e) := by
    have hc1 : Continuous (fun z : Plane => z 0) := by fun_prop
    have hc2 : Continuous (fun z : Plane => upper (z 0)) := by unfold upper; fun_prop
    have hc3 : Continuous (fun z : Plane => |z 1|) := by fun_prop
    apply (isCompact_closedBall (0:Plane) (a+1+e)).of_isClosed_subset
    · exact (isClosed_Icc.preimage hc1).inter (isClosed_le hc3 hc2)
    · intro z hz
      have h0 := hz.1
      have h1 := hz.2
      have h2 : |z 1| ≤ e := h1.trans ((div_le_iff₀ (by positivity : 0 < 1+a)).mpr
        (by nlinarith [h0.1]))
      have h3 : |z 0| ≤ a+1 := abs_le.mpr ⟨by linarith [h0.1],by linarith [h0.2]⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      apply le_of_sq_le_sq _ (by positivity)
      rw [Pyramid.plane_sq]
      have h4 := sq_le_sq.mpr (h2.trans (le_abs_self e))
      have h5 := sq_le_sq.mpr (h3.trans (le_abs_self (a+1)))
      nlinarith
  let g := (tri a e).indicator (fun z : Plane => f (z 0))
  have hg : Integrable g volume :=
    (integrable_indicator_iff hb.measurableSet).mpr (hc.continuousOn.integrableOn_compact hb)
  have hi := (toPlane_pres.integrable_comp_emb toPlane.measurableEmbedding).mpr hg
  have slice (u : ℝ) : (∫ v : ℝ, g (toPlane (u,v))) =
      (Icc (-a) 1).indicator (fun y => (2 * upper y) * f y) u := by
    have on (v : ℝ) : toPlane (u,v) ∈ tri a e ↔ u ∈ Icc (-a) 1 ∧ |v| ≤ upper u := Iff.rfl
    by_cases h : u ∈ Icc (-a) 1
    · rw [indicator_of_mem h]
      have hh : 0 ≤ upper u := div_nonneg (mul_nonneg he.le (sub_nonneg.mpr h.2)) (by positivity)
      have eq : (fun v => g (toPlane (u,v))) =
          (Icc (-(upper u)) (upper u)).indicator (fun _ => f u) := by
        ext v
        by_cases hv : |v| ≤ upper u
        · unfold g
          rw [indicator_of_mem ((on v).mpr ⟨h,hv⟩),
            indicator_of_mem (show v ∈ Icc _ _ from abs_le.mp hv)]
          rfl
        · unfold g
          rw [indicator_of_notMem (fun hz => hv ((on _).mp hz).2),
            indicator_of_notMem (show v ∉ Icc (-(upper u)) (upper u) from fun hz => hv (abs_le.mpr hz))]
      rw [eq,integral_indicator measurableSet_Icc,setIntegral_const,Real.volume_real_Icc,
        smul_eq_mul,max_eq_left (by linarith)]
      ring
    · rw [indicator_of_notMem h]
      have hh : (fun v => g (toPlane (u,v))) = (fun _ : ℝ => (0:ℝ)) := by
        ext v
        exact indicator_of_notMem (fun hz => h ((on v).mp hz).1) _
      rw [hh,integral_zero]
  rw [← integral_indicator hb.measurableSet, ← toPlane_pres.integral_comp toPlane.measurableEmbedding]
  change (∫ y, (g ∘ toPlane) y ∂volume.prod volume) = _
  rw [integral_prod _ hi]
  change (∫ u : ℝ, ∫ v : ℝ, g (toPlane (u,v))) = _
  simp_rw [slice]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -a ≤ 1)]
  have heq := intervalIntegral.smul_integral_comp_sub_mul (a := (0:ℝ)) (b := 1)
    (fun y => 2 * upper y * f y) (1+a) 1
  rw [show 1-(1+a)*1 = -a by ring, show 1-(1+a)*0 = 1 by ring] at heq
  rw [← heq, smul_eq_mul, mul_assoc (1+a) e _, ← intervalIntegral.integral_const_mul e]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  unfold upper
  have hp : 0 < 1+a := by positivity
  field_simp; ring

end SharpExamples
#print axioms SharpExamples.slice_formula
