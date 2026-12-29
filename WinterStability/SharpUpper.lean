module

public import WinterStability.SharpFubini
public import WinterStability.RayWinter
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section
open WinterLaw MeasureTheory Set Filter Topology
set_option maxHeartbeats 900000
namespace SharpExamples

lemma lower_weight {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    weight s - 3*t/2 ≤ weight (s+t) := by
  have hw : weight s ≤ 1 := by
    have H := (loss_bounds hs).1
    unfold loss at H
    linarith [show 0 ≤ s/(1+s) by positivity]
  have hw' : weight t ≤ 1 := by
    have H := (loss_bounds ht).1
    unfold loss at H
    linarith [show 0 ≤ t/(1+t) by positivity]
  have hl := (loss_bounds ht).2
  unfold loss at hl
  have h1 : 1 + (s+t) ≤ (1+s)*(1+t) := by nlinarith
  calc
    _ ≤ weight s * weight t := by nlinarith
    _ ≤ _ := by
      unfold weight
      rw [div_mul_div_comm, one_mul, mul_mul_mul_comm (1+s),
        ← Real.sqrt_mul (by positivity)]
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul h1 (Real.sqrt_le_sqrt h1) (by positivity) (by positivity))

lemma tri_area {a e : ℝ} (ha : 0 < a) (he : 0 < e) :
    volume.real (tri a e) = (1+a)*e := by
  have h := slice_formula ha he (fun _ => 1) continuous_const
  have g := RayWinter.lower (le_refl (0:ℝ))
  simp [weight] at g
  rw [setIntegral_const,smul_eq_mul,mul_one] at h
  simp only [mul_one] at h
  rw [h,g]
  ring

theorem estimate {x a e : ℝ} (hx : 0 < x) (ha : 0 < a) (he : 0 < e)
    (hr : a^2 + e^2 ≤ 1) :
    ExtremumWinter.J x a - 3*x^2*e^2/2 ≤ (examplePyr hx ha he hr).M := by
  let p := examplePyr hx ha he hr
  let f := fun y : ℝ => weight ((x*y)^2)
  let c := 3*x^2*e^2/2
  have hf : Continuous f := by unfold f weight; fun_prop (disch := intros; positivity)
  have hc : Continuous (fun z : Plane => f (z 0) - c) := by fun_prop
  have hg : Continuous (fun z : Plane => weight (x^2*‖z‖^2)) := by
    unfold weight; fun_prop (disch := intros; positivity)
  have hp : p.E = tri a e := example_polar hx ha he hr
  have hm : (∫ z in p.E, f (z 0) - c) ≤ (∫ z in p.E, weight (x^2*‖z‖^2)) := by
    refine setIntegral_mono_on (hc.continuousOn.integrableOn_compact p.compact)
      (hg.continuousOn.integrableOn_compact p.compact) p.closed.measurableSet ?_
    intro z hz
    rw [hp] at hz
    have hy : |z 1| ≤ e := hz.2.trans ((div_le_iff₀ (by positivity : 0 < 1+a)).mpr
      (by nlinarith [hz.1.1]))
    have h2 := sq_le_sq.mpr (hy.trans (le_abs_self e))
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg x)
    unfold f c
    rw [Pyramid.plane_sq, mul_add, mul_pow]
    refine le_trans ?_ (lower_weight (by positivity) (by positivity))
    linarith
  have hF : Continuous (fun z : Plane => f (z 0)) := by fun_prop
  rw [integral_sub (hF.continuousOn.integrableOn_compact p.compact)
      (continuous_const.continuousOn.integrableOn_compact p.compact),
      setIntegral_const,smul_eq_mul,hp,tri_area ha he,slice_formula ha he f hf] at hm
  unfold f c at hm
  rw [RayWinter.upper hx] at hm
  change _ ≤ (x^2 * ∫ z in p.E, weight (x^2*‖z‖^2))/(volume.real p.E * x^2)
  rw [hp, tri_area ha he]
  apply (le_div_iff₀ (by positivity)).mpr
  convert mul_le_mul_of_nonneg_left hm (sq_nonneg x) using 1
  ring

theorem sharp_upper {x c δ : ℝ} (hx : 0 < x) (hc : 0 < c)
    (h : c^3 = ExtremumWinter.S x + x) (hd : 0 < δ) :
    ∃ (q : Pyramid) (e : ℝ), 0 < e ∧ (ExtremumWinter.t c)^2 + e^2 ≤ 1 ∧ q.h = x ∧ q.r = 1 ∧
      q.B = base (ExtremumWinter.t c) e ∧ q.E = tri (ExtremumWinter.t c) e ∧
      8/(c+1/c)^3 - δ < q.M := by
  obtain ⟨ha,ha',_,hh⟩ := ExtremumWinter.equality_parameter hx hc h
  let a := ExtremumWinter.t c
  have hk : 0 < δ / (3*x^2) := by positivity
  let e := min (1/2) (Real.sqrt (δ/(3*x^2)))
  have he : 0 < e := by unfold e; positivity
  have he1 : e ≤ 1/2 := min_le_left _ _
  have he2 : e^2 ≤ δ/(3*x^2) :=
    (pow_le_pow_left₀ he.le (min_le_right _ _) 2).trans_eq (Real.sq_sqrt hk.le)
  have hr : a^2+e^2 ≤ 1 := by unfold a; nlinarith
  refine ⟨examplePyr hx ha he hr,e,he,hr,rfl,rfl,rfl,example_polar hx ha he hr,?_⟩
  apply lt_of_lt_of_le _ (estimate hx ha he hr)
  rw [(hh _).mpr rfl]
  linarith [(le_div_iff₀ (by positivity : 0 < 3*x^2)).mp he2]

theorem base_to_polygon {q : Pyramid} {a e : ℝ} (ha : 0 < a) (he : 0 < e)
    (hr : a^2 + e^2 ≤ 1) (hB : q.B = base a e) (hR : q.r = 1) :
    ∃ g : Polygon (Fin 3), g.toPyramid = q := by
  let v : Fin 3 → Plane := ![!₂[1,0],!₂[-a,e],!₂[-a,-e]]
  have hs : ∀ i, 0 < ‖v i‖ ∧ ‖v i‖ ≤ 1 := by
    intro i
    suffices h : 0 < ‖v i‖^2 ∧ ‖v i‖^2 ≤ 1 by
      exact ⟨by nlinarith [norm_nonneg (v i)], by nlinarith⟩
    rw [Pyramid.plane_sq]
    fin_cases i
    · change 0 < (1:ℝ)^2 + 0^2 ∧ (1:ℝ)^2 + 0^2 ≤ 1
      norm_num
    · change 0 < (-a)^2 + e^2 ∧ (-a)^2 + e^2 ≤ 1
      rw [neg_sq]
      exact ⟨by positivity,hr⟩
    · change 0 < (-a)^2 + (-e)^2 ∧ (-a)^2 + (-e)^2 ≤ 1
      rw [neg_sq,neg_sq]
      exact ⟨by positivity,hr⟩
  let f := fun i => (1 / ‖v i‖) • v i
  let o := fun i => 1 / ‖v i‖
  have eq (z : Plane) (i : Fin 3) : @inner ℝ Plane _ (f i) z ≤ o i ↔
      @inner ℝ Plane _ (v i) z ≤ 1 := by
    unfold f o
    rw [real_inner_smul_left]
    conv_rhs => rw [← mul_le_mul_iff_right₀ (one_div_pos.mpr (hs i).1)]
    rw [mul_one]
  have eqB : {z : Plane | ∀ i, @inner ℝ Plane _ (f i) z ≤ o i} = q.B := by
    rw [hB]
    ext z
    simp only [mem_setOf_eq,eq]
    constructor
    · intro hz
      have h0 := hz 0
      have h1 := hz 1
      have h2 := hz 2
      rw [inner2] at h0 h1 h2
      change 1*z 0 + 0*z 1 ≤ 1 at h0
      change -a*z 0 + e*z 1 ≤ 1 at h1
      change -a*z 0 + -e*z 1 ≤ 1 at h2
      refine ⟨by linarith,?_⟩
      rcases le_total 0 (z 1) with ht|ht
      · rw [abs_of_nonneg ht]
        exact h1
      · rw [abs_of_nonpos ht,mul_neg,← neg_mul]
        exact h2
    · rintro ⟨h0,h1⟩ i
      rw [inner2]
      fin_cases i
      · change 1*z 0 + 0*z 1 ≤ 1
        simpa using h0
      · change -a*z 0 + e*z 1 ≤ 1
        nlinarith [le_abs_self (z 1)]
      · change -a*z 0 + -e*z 1 ≤ 1
        nlinarith [neg_le_abs (z 1)]
  let g : Polygon (Fin 3) := {
    normal := f
    offset := o
    unit := by
      intro i
      unfold f
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr (hs i).1),
        div_mul_cancel₀ _ (hs i).1.ne']
    positive := fun i => one_div_pos.mpr (hs i).1
    bounded := eqB.symm ▸ q.bounded
    h := q.h
    hp := q.hp }
  have hnorm : ‖v 0‖ = 1 := by
    have hu := Pyramid.plane_sq (v 0)
    change ‖v 0‖^2 = (1:ℝ)^2 + 0^2 at hu
    nlinarith [(hs 0).1]
  have hr' : g.toPyramid.r = q.r := by
    rw [hR]
    change 1/‖v g.near‖ = 1
    apply le_antisymm
    · have h := g.minimal 0
      change 1/‖v g.near‖ ≤ 1/‖v 0‖ at h
      simpa [hnorm] using h
    · apply (le_div_iff₀ (hs g.near).1).mpr
      simpa using (hs g.near).2
  have hq : g.toPyramid.B = q.B := eqB
  have hh : g.toPyramid.h = q.h := rfl
  refine ⟨g,?_⟩
  suffices H : ∀ p r : Pyramid, p.B = r.B → p.h = r.h → p.r = r.r → p = r from
    H _ _ hq hh hr'
  rintro ⟨B,h,r,_,_,_,_,_⟩ ⟨B',h',r',_,_,_,_,_⟩
  simp only [Pyramid.mk.injEq]
  exact fun h₁ h₂ h₃ => ⟨h₁,h₂,h₃⟩

theorem upper_polygon {x c δ : ℝ} (hx : 0 < x) (hc : 0 < c)
    (h : c^3 = ExtremumWinter.S x + x) (hd : 0 < δ) :
    ∃ g : Polygon (Fin 3), g.h = x ∧ g.toPyramid.r = 1 ∧
      8/(c+1/c)^3 - δ < g.toPyramid.M := by
  obtain ⟨q,e,he,hr,hx',hr',hB,_,hm⟩ := sharp_upper hx hc h hd
  obtain ⟨g,hg⟩ := base_to_polygon (ExtremumWinter.equality_parameter hx hc h).1 he hr hB hr'
  refine ⟨g,?_⟩
  change g.toPyramid.h = x ∧ _
  rw [hg]
  exact ⟨hx',hr',hm⟩

end SharpExamples
#print axioms SharpExamples.tri_area
#print axioms SharpExamples.estimate
#print axioms SharpExamples.sharp_upper
#print axioms SharpExamples.base_to_polygon
#print axioms SharpExamples.upper_polygon
