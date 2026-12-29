module

public import WinterStability.SharpUpper
public import WinterStability.UpperWinter
public import WinterStability.LowerWinter

@[expose] public section

/-! Lower sharpness already holds for triangles. We use a rescaled triangle
with horizontal apex 1 and opposite edge at -a. Its circumradius about the
marked origin is 1/t and its projected average has a removable singularity. -/
noncomputable section
open WinterLaw MeasureTheory Set Filter Topology SharpExamples ConeWinter
set_option maxHeartbeats 1300000
namespace FixedWinter

/-- Duality calculation from SharpExamples.example_polar, with no restriction
on the radius. The half-plane constraints are independent of the height. -/
lemma polar_free {a e : ℝ} (ha : 0 < a) (he : 0 < e) (q : Pyramid)
    (hB : q.B = base a e) : q.E = tri a e := by
  have hp : 0 < 1+a := by positivity
  unfold Pyramid.E
  rw [hB]
  ext z
  change (∀ w ∈ base a e, @inner ℝ Plane _ z w ≤ 1) ↔
    z 0 ∈ Icc (-a) 1 ∧ |z 1| ≤ e * (1-z 0)/(1+a)
  constructor
  · intro h
    have h0 : -a ≤ z 0 := by
      have hb : (!₂[-1/a,0] : Plane) ∈ base a e := by
        change -1/a ≤ 1 ∧ -a * (-1/a) + e * |(0:ℝ)| ≤ 1
        constructor
        · rw [div_le_iff₀ ha]; linarith
        · rw [abs_zero, mul_zero, add_zero]
          exact le_of_eq (by field_simp)
      have hz := h _ hb
      rw [inner2] at hz
      change z 0 * (-1/a) + z 1 * 0 ≤ 1 at hz
      rw [mul_zero,add_zero,← mul_div_assoc,div_le_iff₀ ha] at hz
      linarith
    have h1 : z 0 + |z 1| *((1+a)/e) ≤ 1 := by
      have all (r : ℝ) (hr' : |r| = (1+a)/e) : z 0 + z 1*r ≤ 1 := by
        have hb : (!₂[1,r] : Plane) ∈ base a e := by
          change (1:ℝ) ≤ 1 ∧ -a*1 + e*|r| ≤ 1
          rw [hr', mul_div_cancel₀ _ he.ne']
          exact ⟨le_rfl,by linarith⟩
        have hz := h _ hb
        rw [inner2] at hz
        change z 0 * 1 + z 1*r ≤ 1 at hz
        simpa using hz
      rcases le_total 0 (z 1) with ht|ht
      · rw [abs_of_nonneg ht]
        exact all _ (abs_of_pos (by positivity))
      · rw [abs_of_nonpos ht, neg_mul, ← mul_neg]
        exact all _ (by rw [abs_neg,abs_of_pos (by positivity : 0 < (1+a)/e)])
    refine ⟨⟨h0,by linarith [show 0 ≤ |z 1| *((1+a)/e) by positivity]⟩,?_⟩
    rw [le_div_iff₀ hp]
    have hn : |z 1| *((1+a)/e) ≤ 1-z 0 := by linarith
    rw [← mul_div_assoc, div_le_iff₀ he] at hn
    linarith
  · rintro ⟨hz,ht⟩ w ⟨h0,h1⟩
    rw [inner2]
    have hm := mul_le_mul ht (show |w 1| ≤ (1+a*w 0)/e from
      (le_div_iff₀ he).mpr (by linarith)) (abs_nonneg _) ((abs_nonneg _).trans ht)
    rw [show e*(1-z 0)/(1+a) * ((1+a*w 0)/e) =
      (1-z 0)*(1+a*w 0)/(1+a) by field_simp <;> ring] at hm
    have h2 := (le_abs_self (z 1 * w 1)).trans ((abs_mul (z 1) (w 1)).le.trans hm)
    have h3 := (le_div_iff₀ hp).mp h2
    exact (le_of_mul_le_mul_right (by
      nlinarith [mul_nonneg (show 0 ≤ z 0+a by linarith [hz.1]) (sub_nonneg.mpr h0)]) hp)

lemma tri_lt_projected {a e : ℝ} (ha : 0 < a) (he : 0 < e) (q : Pyramid)
    (hB : q.B = base a e) : q.M < ExtremumWinter.J q.h a := by
  let v : Plane := !₂[1,0]
  have hv : ‖v‖ = 1 := by
    have H := Pyramid.plane_sq v
    change ‖v‖^2 = (1:ℝ)^2 + 0^2 at H
    nlinarith [norm_nonneg v]
  let f := fun y : ℝ => weight ((q.h*y)^2)
  have heq : shadow q v = fun z : Plane => f (z 0) := by
    funext z
    unfold shadow f
    rw [inner2]
    change weight ((q.h * (z 0 * 1 + z 1 * 0))^2) = _
    simp
  have hc : Continuous f := by unfold f weight; fun_prop (disch := intros; positivity)
  have hp := polar_free ha he q hB
  apply (mul_lt_mul_iff_left₀ q.area_pos).mp
  rw [average, mul_comm (ExtremumWinter.J q.h a)]
  apply lt_of_lt_of_eq (strict_shadow q hv)
  rw [heq, Pyramid.A, hp, tri_area ha he, slice_formula ha he f hc]
  unfold f
  rw [RayWinter.upper q.hp]

/-- Every tip on the unit circle furnishes a supporting direction for
the base of the correctly rescaled triangle. -/
lemma triangle_at {x a t : ℝ} (hx : 0 < x) (ha : 0 < a) (ht : 0 < t)
    (ht1 : t ≤ 1) (hn : (a*t)^2+t^2 = 1) :
    ∃ q : Pyramid, q.B = base a 1 ∧ q.h = x*t ∧ q.r = t := by
  let n : Plane := !₂[-(a*t),t]
  have hnorm : ‖n‖ = 1 := by
    have H := Pyramid.plane_sq n
    change ‖n‖^2 = (-(a*t))^2 + t^2 at H
    rw [neg_sq,hn] at H
    nlinarith [norm_nonneg n]
  have incl : Metric.closedBall (0:Plane) t ⊆ base a 1 := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    refine ⟨(le_abs_self (w 0)).trans ?_, ?_⟩
    · simpa [Real.norm_eq_abs] using ((PiLp.norm_apply_le w 0).trans hw).trans ht1
    let u : Plane := !₂[w 0,|w 1|]
    have hu : ‖u‖ ≤ t := by
      apply le_of_sq_le_sq _ ht.le
      rw [Pyramid.plane_sq]
      change (w 0)^2 + |w 1|^2 ≤ t^2
      rw [sq_abs, ← Pyramid.plane_sq]
      exact pow_le_pow_left₀ (norm_nonneg w) hw 2
    have H := real_inner_le_norm n u
    rw [inner2,hnorm,one_mul] at H
    change -(a*t) * w 0 + t * |w 1| ≤ ‖u‖ at H
    exact le_of_mul_le_mul_left (by nlinarith) ht
  have hs : ∀ w ∈ base a 1, @inner ℝ Plane _ n w ≤ t := by
    intro w hw
    rw [inner2]
    change -(a*t) * w 0 + t*w 1 ≤ t
    have H := hw.2
    have H' : -a * w 0 + w 1 ≤ 1 := by linarith [le_abs_self (w 1)]
    nlinarith [mul_le_mul_of_nonneg_left H' ht.le]
  exact ⟨⟨base a 1, x*t, t, mul_pos hx ht, ht, incl,
    base_bounded ha one_pos, ⟨n,hnorm,hs⟩⟩, rfl,rfl,rfl⟩

/-- Projection formula after cancelling the singular factor 1/t. -/
def Jreg (x t : ℝ) : ℝ :=
  let Z := Real.sqrt (1 + (x * Real.sqrt (1-t^2))^2)
  2 / (Z * (Z * Real.sqrt (1 + (x*t)^2) + 1 - x^2*t*Real.sqrt (1-t^2)))

lemma Jreg_zero (x : ℝ) : Jreg x 0 = floorW x := by
  simp [Jreg, floorW, add_comm]

lemma Jreg_cont (x : ℝ) : ContinuousAt (Jreg x) 0 := by
  unfold Jreg
  apply ContinuousAt.div
  · exact continuousAt_const
  · fun_prop
  · simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, add_zero,
      Real.sqrt_one, mul_one, zero_mul]
    positivity

lemma Jreg_eq (x : ℝ) {t : ℝ} (ht : 0 < t) :
    ExtremumWinter.J (x*t) (Real.sqrt (1-t^2)/t) = Jreg x t := by
  unfold ExtremumWinter.J ExtremumWinter.D ExtremumWinter.Z ExtremumWinter.S Jreg
  have H : (x*t)^2*(Real.sqrt (1-t^2)/t)^2 = (x*Real.sqrt (1-t^2))^2 := by
    field_simp <;> ring
  have H' : (x*t)^2*(Real.sqrt (1-t^2)/t) = x^2*t*Real.sqrt (1-t^2) := by
    field_simp <;> ring
  rw [H,H']

theorem low_triangle {x δ : ℝ} (hx : 0 < x) (hd : 0 < δ) :
    ∃ (q : Pyramid) (a e : ℝ), 0 < a ∧ 0 < e ∧ q.B = SharpExamples.base a e ∧
      q.h/q.r = x ∧ q.M < ConeWinter.floorW x + δ := by
  obtain ⟨d,hp,h⟩ := Metric.continuousAt_iff.mp (Jreg_cont x) δ hd
  let t := min (d/2) (1/2)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t < d := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have ht1 : t ≤ 1/2 := min_le_right _ _
  have hs : 0 < 1-t^2 := by nlinarith
  let a := Real.sqrt (1-t^2)/t
  have ha : 0 < a := by unfold a; positivity
  have hn : (a*t)^2+t^2 = 1 := by
    unfold a
    rw [div_mul_cancel₀ _ ht.ne', Real.sq_sqrt hs.le]
    ring
  obtain ⟨q,hB,hh,hr⟩ := triangle_at hx ha ht (by linarith) hn
  refine ⟨q,a,1,ha,one_pos,hB,?_,?_⟩
  · rw [hh,hr,mul_div_cancel_right₀ _ ht.ne']
  · apply lt_trans (tri_lt_projected ha one_pos q hB)
    rw [hh, show ExtremumWinter.J (x*t) a = Jreg x t from Jreg_eq _ ht]
    have H := h (show dist t 0 < d by rw [Real.dist_eq,sub_zero,abs_of_pos ht]; exact ht')
    rw [Real.dist_eq,Jreg_zero] at H
    linarith [(abs_lt.mp H).2]

end FixedWinter
#print axioms FixedWinter.polar_free
#print axioms FixedWinter.tri_lt_projected
#print axioms FixedWinter.triangle_at
#print axioms FixedWinter.Jreg_zero
#print axioms FixedWinter.Jreg_cont
#print axioms FixedWinter.Jreg_eq
#print axioms FixedWinter.low_triangle
