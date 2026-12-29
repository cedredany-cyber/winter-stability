module

public import WinterStability.WinterArea

@[expose] public section

noncomputable section
open WinterLaw MeasureTheory Set Filter Topology
set_option maxHeartbeats 900000
namespace SharpExamples

def base (a e : ℝ) : Set Plane :=
  {w | w 0 ≤ 1 ∧ -a * w 0 + e * |w 1| ≤ 1}

def tri (a e : ℝ) : Set Plane :=
  {z | z 0 ∈ Icc (-a) 1 ∧ |z 1| ≤ e * (1-z 0)/(1+a)}

lemma inner2 (z w : Plane) :
    @inner ℝ Plane _ z w = z 0 * w 0 + z 1 * w 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

lemma base_bounded {a e : ℝ} (ha : 0 < a) (he : 0 < e) :
    Bornology.IsBounded (base a e) := by
  let d := 1 + 1/a
  let c := (1+a*d)/e
  have hd : 0 < d := by unfold d; positivity
  have hc : 0 < c := by unfold c; positivity
  apply (Metric.isBounded_closedBall (x := (0:Plane)) (r := d+c)).subset
  intro w hw
  change w 0 ≤ 1 ∧ -a * w 0 + e * |w 1| ≤ 1 at hw
  have hw0 : |w 0| ≤ d := by
    have low : -w 0 ≤ 1/a := by
      apply (le_div_iff₀ ha).mpr
      nlinarith [mul_nonneg he.le (abs_nonneg (w 1))]
    unfold d
    exact abs_le.mpr ⟨by linarith, by linarith [one_div_pos.mpr ha]⟩
  have hw1 : |w 1| ≤ c := by
    apply (le_div_iff₀ he).mpr
    nlinarith [(abs_le.mp hw0).2]
  rw [Metric.mem_closedBall, dist_zero_right]
  apply le_of_sq_le_sq _ (by positivity)
  rw [Pyramid.plane_sq]
  have h0 := sq_le_sq.mpr (hw0.trans (le_abs_self d))
  have h1 := sq_le_sq.mpr (hw1.trans (le_abs_self c))
  nlinarith

lemma base_disk {a e : ℝ} (hr : a^2+e^2 ≤ 1) :
    Metric.closedBall (0:Plane) 1 ⊆ base a e := by
  intro w hw
  rw [Metric.mem_closedBall, dist_zero_right] at hw
  refine ⟨(le_abs_self (w 0)).trans ?_, ?_⟩
  · simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le w 0).trans hw
  have h := (real_inner_le_norm (!₂[-a,e] : Plane) (!₂[w 0, |w 1|] : Plane))
  rw [inner2] at h
  have h1 : ‖(!₂[-a,e] : Plane)‖ ≤ 1 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [Pyramid.plane_sq]
    change (-a)^2 + e^2 ≤ _
    simpa using hr
  have h2 : ‖(!₂[w 0, |w 1|] : Plane)‖ ≤ 1 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [Pyramid.plane_sq]
    change (w 0)^2 + |w 1|^2 ≤ _
    rw [sq_abs, ← Pyramid.plane_sq]
    exact pow_le_pow_left₀ (norm_nonneg w) hw 2
  exact h.trans ((mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans (by norm_num))

def examplePyr {x a e : ℝ} (hx : 0 < x) (ha : 0 < a) (he : 0 < e)
    (hr : a^2 + e^2 ≤ 1) : Pyramid where
  B := base a e
  h := x
  r := 1
  hp := hx
  rp := one_pos
  disk := base_disk hr
  bounded := base_bounded ha he
  support := by
    refine ⟨!₂[1,0], ?_, ?_⟩
    · have h := Pyramid.plane_sq (!₂[1,0] : Plane)
      change ‖(!₂[1,0] : Plane)‖^2 = (1:ℝ)^2 + 0^2 at h
      nlinarith [norm_nonneg (!₂[1,0] : Plane)]
    · intro w hw
      rw [inner2]
      change (1:ℝ)*w 0 + 0*w 1 ≤ _
      simpa using hw.1

theorem example_polar {x a e : ℝ} (hx : 0 < x) (ha : 0 < a) (he : 0 < e)
    (hr : a^2 + e^2 ≤ 1) :
    (examplePyr hx ha he hr).E = tri a e := by
  have hp : 0 < 1+a := by positivity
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

end SharpExamples
#print axioms SharpExamples.examplePyr
#print axioms SharpExamples.example_polar
