module

public import WinterStability.WinterHull
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

set_option maxHeartbeats 1300000
noncomputable section
open MeasureTheory Set Filter Topology WinterLaw
open scoped Pointwise
namespace ConeWinter

def ray (v z : Plane) (t : ℝ) : Plane := (1-t) • v + t • z
def radial (v : Plane) (f : Plane → ℝ) (z : Plane) :=
  ∫ t in (0:ℝ)..1, 2*t*f (ray v z t)
lemma shrink (v z : Plane) (t s : ℝ) : ray v (ray v z s) t = ray v z (s*t) := by
  unfold ray
  rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
  ring_nf
lemma radial_cont (v : Plane) {f : Plane → ℝ} (hf : Continuous f) :
    Continuous (radial v f) := by
  let g : Plane → ℝ → ℝ := fun z t => 2*t*f (ray v z t)
  have hc : Continuous g.uncurry := by unfold Function.uncurry g ray; fun_prop
  unfold radial
  simp only [intervalIntegral.integral_of_le zero_le_one, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact continuous_parametric_integral_of_continuous (μ := volume) hc isCompact_Icc

lemma swap {E : Set Plane} (hc : IsCompact E) (g : Plane → ℝ → ℝ)
    (hg : Continuous g.uncurry) {a b : ℝ} (hab : a ≤ b) :
    (∫ z in E, ∫ t in a..b, g z t) = ∫ t in a..b, ∫ z in E, g z t := by
  simp only [intervalIntegral.integral_of_le hab, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  apply integral_integral_swap (f:=g)
  rw [Measure.prod_restrict]
  exact hg.continuousOn.integrableOn_compact (hc.prod isCompact_Icc)

lemma scale (E : Set Plane) (v : Plane) (f : Plane → ℝ) {s : ℝ} (hs : 0 < s) :
    (∫ z in E, s^2 * f (ray v z s)) =
      ∫ z in (fun z => (1-s) • v + z) '' (s • E), f z := by
  let a := (1-s) • v
  have shift : (fun z => a + z) ⁻¹' ((fun z => a + z) '' (s • E)) = s • E :=
    Set.preimage_image_eq _ (add_right_injective a)
  have hi := (measurePreserving_add_left (volume : Measure Plane) a).setIntegral_preimage_emb
    (MeasurableEquiv.addLeft a).measurableEmbedding f ((fun z => a + z) '' (s • E))
  rw [shift] at hi
  change (∫ z in E, s^2 * (fun w => f (a + w)) (s • z)) = _
  rw [integral_const_mul, Measure.setIntegral_comp_smul_of_pos volume (fun w => f (a+w)) E hs]
  simp only [Plane,finrank_euclideanSpace,Fintype.card_fin,smul_eq_mul] at *
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity : s^2 ≠ 0), one_mul]
  exact hi

lemma shrink_integral (v : Plane) (f : Plane → ℝ) (z : Plane) (s : ℝ) :
    s^2 * radial v f (ray v z s) = ∫ t in (0:ℝ)..s, 2*t*f (ray v z t) := by
  have hi := intervalIntegral.smul_integral_comp_mul_left (a := (0:ℝ)) (b:=1)
    (fun t => 2*t*f (ray v z t)) s
  rw [mul_zero,mul_one,smul_eq_mul] at hi
  rw [← hi,radial,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp
  rw [shrink]
  ring

theorem transfer {E : Set Plane} (hc : IsCompact E) {v : Plane}
    (conv : ∀ z ∈ E, ∀ s ∈ Icc (0:ℝ) 1, ray v z s ∈ E)
    {f : Plane → ℝ} (hf : Continuous f)
    (hp : ∀ z ∈ E, 0 ≤ radial v f z) : 0 ≤ ∫ z in E, f z := by
  let g : Plane → ℝ → ℝ := fun z t => 2*t*f (ray v z t)
  let G := fun t => ∫ z in E, g z t
  have cg : Continuous g.uncurry := by unfold Function.uncurry g ray; fun_prop
  have cG : Continuous G := continuous_parametric_integral_of_continuous (μ := volume)
    (f:=fun t z => g z t) (by unfold Function.uncurry g ray; fun_prop) hc
  by_contra! h
  have neg : G 1 < 0 := by
    simp only [G,g,ray,sub_self,zero_smul,one_smul,zero_add,mul_one,integral_const_mul]
    linarith
  obtain ⟨s,hs0,hs1,hG⟩ : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∀ t ∈ Icc s 1, G t < 0 := by
    obtain ⟨l,r,hr,hr'⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (show {t | G t < 0} ∈ 𝓝 (1:ℝ) from cG.continuousAt.eventually (gt_mem_nhds neg))
    obtain ⟨s,hs,hs1⟩ := exists_between (max_lt (show (0:ℝ)<1 by norm_num) hr.1)
    exact ⟨s,(max_lt_iff.mp hs).1,hs1,fun t ht =>
      hr' ⟨(max_lt_iff.mp hs).2.trans_le ht.1,ht.2.trans_lt hr.2⟩⟩
  have hi : (∫ t in s..1, G t) < 0 := by
    have hu := intervalIntegral.integral_pos (f:=fun t => -G t) hs1 cG.neg.continuousOn
      (fun t ht => neg_nonneg.mpr (hG t ⟨ht.1.le,ht.2⟩).le)
      ⟨1,⟨hs1.le,le_rfl⟩,neg_pos.mpr neg⟩
    rw [intervalIntegral.integral_neg] at hu
    exact neg_pos.mp hu
  have hr := radial_cont v hf
  have hsub : ((fun z => (1-s) • v + z) '' (s • E)) ⊆ E := by
    rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact conv z hz s ⟨hs0.le,hs1.le⟩
  have hm := setIntegral_mono_set (hr.continuousOn.integrableOn_compact (μ := volume) hc)
    ((ae_restrict_mem hc.measurableSet).mono hp) (Eventually.of_forall hsub)
  have hm' := (scale E v (radial v f) hs0).trans_le hm
  have ha : (∫ t in (0:ℝ)..s, G t) ≤ ∫ t in (0:ℝ)..1, G t := by
    unfold G
    rw [← swap hc g cg hs0.le, ← swap hc g cg zero_le_one]
    simp_rw [shrink_integral] at hm'
    exact hm'
  have H := intervalIntegral.integral_add_adjacent_intervals
    (cG.intervalIntegrable (μ := volume) (0:ℝ) s) (cG.intervalIntegrable (μ := volume) s 1)
  linarith
end ConeWinter
#print axioms ConeWinter.transfer
