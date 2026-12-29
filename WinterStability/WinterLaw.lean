module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section

set_option maxHeartbeats 1200000
/- Winter. Angular mass in the slope chart, with Lebesgue area on the real plane. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Pointwise
namespace WinterLaw
abbrev Plane := EuclideanSpace ℝ (Fin 2)
def weight (s : ℝ) : ℝ := 1 / ((1+s) * Real.sqrt (1+s))
def loss (s : ℝ) : ℝ := 1 - weight s
lemma loss_bounds {s : ℝ} (hs : 0 ≤ s) :
    s/(1+s) ≤ loss s ∧ loss s ≤ 3*s/2 := by
  let y := Real.sqrt (1+s)
  have hy : 1 ≤ y := by
    exact Real.one_le_sqrt.mpr (by linarith)
  have hy2 : y^2 = 1+s := Real.sq_sqrt (by linarith)
  have hp : 0 < 1+s := by linarith
  have yp : 0 < y := by linarith
  change s/(1+s) ≤ 1 - 1/((1+s)*y) ∧ 1 - 1/((1+s)*y) ≤ 3*s/2
  constructor
  · calc
      s/(1+s) = 1 - 1/(1+s) := by field_simp; ring
      _ ≤ _ := sub_le_sub_left (one_div_le_one_div_of_le hp (le_mul_of_one_le_right hp.le hy)) _
  · rw [show s = y^2-1 by linarith]
    have h : 0 < y^2 := by positivity
    rw [show 1+(y^2-1) = y^2 by ring]
    rw [sub_le_comm, le_div_iff₀ (by positivity)]
    nlinarith [show 0 ≤ (y-1)^2 * (3*y^3+6*y^2+4*y+2) by positivity]

structure Pyramid where
  B : Set Plane
  h : ℝ
  r : ℝ
  hp : 0 < h
  rp : 0 < r
  disk : Metric.closedBall (0 : Plane) r ⊆ B
  bounded : Bornology.IsBounded B
  support : ∃ n : Plane, ‖n‖ = 1 ∧ ∀ z ∈ B, @inner ℝ Plane _ n z ≤ r

namespace Pyramid
variable (p : Pyramid)
def E : Set Plane := {u | ∀ z ∈ p.B, @inner ℝ Plane _ u z ≤ 1}
def A : ℝ := volume.real p.E
def T : ℝ := p.h^2 * ∫ u in p.E, weight (p.h^2*‖u‖^2)
def M : ℝ := p.T/(p.A*p.h^2)
def X : ℝ := p.h/p.r

lemma normal (u : Plane) :
    u ∈ p.E ↔ ∀ z ∈ p.B, @inner ℝ Plane _ (p.h • u) z ≤ p.h := by
  have step (x : ℝ) : p.h * x ≤ p.h ↔ x ≤ 1 := by
    conv_rhs => rw [← mul_le_mul_iff_right₀ p.hp]
    rw [mul_one]
  simp only [E, Set.mem_ofPred_eq, real_inner_smul_left, step]

lemma radius {u : Plane} (hu : u ∈ p.E) : ‖u‖ ≤ 1/p.r := by
  by_cases hz : u = 0
  · simp [hz, p.rp.le]
  have hn := norm_pos_iff.mpr hz
  have h := hu ((p.r/‖u‖) • u) (p.disk (by
    simp [Metric.mem_closedBall, norm_smul, abs_of_pos p.rp, Real.norm_eq_abs,
      div_mul_cancel₀ _ hn.ne']))
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at h
  apply (le_div_iff₀ p.rp).mpr
  convert h using 1
  field_simp <;> ring

lemma extreme : ∃ v ∈ p.E, ‖v‖ = 1/p.r := by
  obtain ⟨n,hn,hs⟩ := p.support
  refine ⟨(1/p.r) • n, ?_, ?_⟩
  · intro z hz
    rw [real_inner_smul_left, one_div, inv_mul_le_iff₀ p.rp, mul_one]
    exact hs z hz
  · rw [norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr p.rp)]

lemma closed : IsClosed p.E := by
  unfold E
  simp only [ofPred_forall]
  exact isClosed_iInter fun z => isClosed_iInter fun _ =>
    isClosed_le (continuous_id.inner continuous_const) continuous_const

lemma compact : IsCompact p.E :=
  (isCompact_closedBall (0 : Plane) (1/p.r)).of_isClosed_subset p.closed
    (by intro u hu; simpa [Metric.mem_closedBall] using p.radius hu)

lemma subset_disk {D : ℝ} (hD : 0 < D) (hb : ∀ z ∈ p.B, ‖z‖ ≤ D) :
    Metric.closedBall (0 : Plane) (1/D) ⊆ p.E := by
  intro u hu z hz
  have hu' : ‖u‖ ≤ 1/D := by simpa [Metric.mem_closedBall] using hu
  exact (real_inner_le_norm u z).trans <| (mul_le_mul hu' (hb z hz)
    (norm_nonneg _) (one_div_pos.mpr hD).le).trans (by rw [div_mul_cancel₀ _ hD.ne'])

lemma area_pos : 0 < p.A := by
  obtain ⟨D,hD,hb⟩ := p.bounded.exists_pos_norm_le
  have hh : Metric.ball (0 : Plane) (1/D) ⊆ p.E :=
    Metric.ball_subset_closedBall.trans (p.subset_disk hD hb)
  exact ENNReal.toReal_pos (ne_of_gt ((Metric.measure_ball_pos volume _ (one_div_pos.mpr hD)).trans_le
    (measure_mono hh))) p.compact.measure_lt_top.ne

def copy (v : Plane) := (fun z : Plane => (3/4 : ℝ) • v + z) ''
    ((1/4 : ℝ) • p.E)
lemma copy_area (v : Plane) : volume.real (p.copy v) = p.A/16 := by
  unfold copy A Measure.real
  have shift (a : Plane) (K : Set Plane) :
      (fun z => a + z) '' K = (fun z => -a + z) ⁻¹' K := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa using hy
    · intro hz
      exact ⟨-a+z, hz, add_neg_cancel_left a z⟩
  rw [shift,measure_preimage_add]
  rw [Measure.addHaar_smul_of_nonneg volume (by norm_num : (0:ℝ) ≤ 1/4),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  simp [finrank_euclideanSpace]
  ring

lemma copy_prop {v : Plane} (hv : v ∈ p.E) (hn : ‖v‖ = 1/p.r) :
    ∀ z ∈ p.copy v, z ∈ p.E ∧ 1/(2*p.r) ≤ ‖z‖ := by
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨u,hu,rfl⟩ := hw
  constructor
  · intro y hy
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
    linarith [hv y hy,hu y hy]
  · have a := norm_sub_norm_le ((3/4 : ℝ) • v) (-((1/4 : ℝ) • u))
    rw [sub_neg_eq_add, norm_neg, norm_smul, norm_smul, hn,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<3/4),
      abs_of_pos (by norm_num : (0:ℝ)<1/4)] at a
    rw [show 1/(2*p.r) = (1/p.r)/2 by ring]
    linarith [p.radius hu]

def lossAt (u : Plane) := loss (p.h^2*‖u‖^2)
lemma integrable : IntegrableOn p.lossAt p.E := by
  have hc : Continuous p.lossAt := by
    unfold lossAt loss weight
    fun_prop (disch := intros; positivity)
  exact hc.continuousOn.integrableOn_compact p.compact

lemma integral_identity : (∫ u in p.E, p.lossAt u) = (1-p.M)*p.A := by
  have h : Continuous (fun u : Plane => weight (p.h^2*‖u‖^2)) := by
    unfold weight
    fun_prop (disch := intros; positivity)
  have hc : IntegrableOn (fun _ : Plane => (1 : ℝ)) p.E :=
    continuous_const.continuousOn.integrableOn_compact p.compact
  unfold lossAt loss M T
  rw [integral_sub hc (h.continuousOn.integrableOn_compact p.compact),setIntegral_const,
    smul_eq_mul, mul_one]
  change p.A - _ = _
  have ha := p.area_pos
  have hp := p.hp
  field_simp <;> ring

lemma nonneg (u : Plane) : 0 ≤ p.lossAt u := by
  apply le_trans _ (loss_bounds (show 0 ≤ p.h^2*‖u‖^2 by positivity)).1
  positivity

theorem bounds :
    p.X^2/(16*(4+p.X^2)) ≤ 1-p.M ∧ 1-p.M ≤ 3*p.X^2/2 := by
  have hr := p.rp
  have hp := p.hp
  have hA := p.area_pos
  obtain ⟨v,hv,hn⟩ := p.extreme
  have sub : p.copy v ⊆ p.E := fun z hz => (p.copy_prop hv hn z hz).1
  have meas : MeasurableSet (p.copy v) := by
    have hc : IsCompact ((1/4:ℝ) • p.E) := p.compact.image (continuous_const.fun_smul continuous_id)
    exact (hc.image (continuous_const.fun_add continuous_id)).measurableSet
  have low : ∀ u ∈ p.copy v, p.X^2/(4+p.X^2) ≤ p.lossAt u := by
    intro u hu
    have hm := (p.copy_prop hv hn u hu).2
    have hk : p.X^2 ≤ 4*(p.h^2*‖u‖^2) := by
      have m : p.X ≤ 2*p.h*‖u‖ := by
        calc
          p.X = 2*p.h*(1/(2*p.r)) := by unfold X; field_simp <;> ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)
      have hx : 0 < p.X := div_pos hp hr
      nlinarith [pow_le_pow_left₀ hx.le m 2]
    refine le_trans ?_ (loss_bounds (show 0 ≤ p.h^2*‖u‖^2 by positivity)).1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have high : ∀ u ∈ p.E, p.lossAt u ≤ 3*p.X^2/2 := by
    intro u hu
    apply le_trans (loss_bounds (show 0 ≤ p.h^2*‖u‖^2 by positivity)).2
    have hm := mul_le_mul_of_nonneg_left (p.radius hu) hp.le
    have hk := pow_le_pow_left₀ (by positivity) hm 2
    rw [mul_pow,show p.h*(1/p.r) = p.X by unfold X; ring] at hk
    linarith
  constructor
  · have cst : IntegrableOn (fun _ : Plane => p.X^2/(4+p.X^2)) (p.copy v) :=
      (continuous_const.continuousOn.integrableOn_compact p.compact).mono_set sub
    have h₁ := setIntegral_mono_on cst (p.integrable.mono_set sub) meas low
    have h₂ : (∫ u in p.copy v, p.lossAt u) ≤ ∫ u in p.E, p.lossAt u :=
      setIntegral_mono_set p.integrable (Filter.Eventually.of_forall p.nonneg)
        (Filter.Eventually.of_forall (fun _ hx => sub hx))
    rw [setIntegral_const, smul_eq_mul, p.copy_area] at h₁
    rw [p.integral_identity] at h₂
    apply (mul_le_mul_iff_left₀ hA).mp
    calc
      _ = p.A/16 * (p.X^2/(4+p.X^2)) := by field_simp <;> ring
      _ ≤ _ := h₁.trans h₂
  · have cst : IntegrableOn (fun _ : Plane => 3*p.X^2/2) p.E :=
      continuous_const.continuousOn.integrableOn_compact p.compact
    have hk := setIntegral_mono_on p.integrable cst p.closed.measurableSet high
    rw [setIntegral_const, smul_eq_mul, p.integral_identity] at hk
    apply (mul_le_mul_iff_left₀ hA).mp
    exact hk.trans_eq (mul_comm _ _)

lemma M_le : p.M ≤ 1 := by
  have h : 0 ≤ 1-p.M := (show 0 ≤ p.X^2/(16*(4+p.X^2)) by positivity).trans p.bounds.1
  linarith

theorem relative (s : ℕ → Pyramid) :
    Tendsto (fun n => (s n).M) atTop (𝓝 1) ↔
    Tendsto (fun n => (s n).h/(s n).r) atTop (𝓝 0) := by
  constructor
  · intro hm
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hk := Metric.tendsto_nhds.mp hm (ε^2/(16*(4+ε^2))) (by positivity)
    filter_upwards [hk] with n hn
    have hx : 0 < (s n).X := div_pos (s n).hp (s n).rp
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (s n).M_le)] at hn
    change dist (s n).X 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_pos hx]
    by_contra! h
    have ht := lt_of_le_of_lt (s n).bounds.1 (show 1-(s n).M < ε^2/(16*(4+ε^2)) by linarith)
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at ht
    nlinarith [pow_le_pow_left₀ hε.le h 2]
  · intro ht
    have hh : Tendsto (fun n => 1-3*(s n).X^2/2) atTop (𝓝 1) := by
      simpa [X] using (tendsto_const_nhds (x := (1:ℝ))).sub
        (((ht.pow 2).const_mul 3).div_const 2)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hh tendsto_const_nhds
      (fun n => by linarith [(s n).bounds.2]) (fun n => (s n).M_le)

def gap : ℝ := p.A*p.h^2-p.T
lemma gap_bounds :
    p.A*p.h^4/(16*(4*p.r^2+p.h^2)) ≤ p.gap ∧
    p.gap ≤ 3*p.A*p.h^4/(2*p.r^2) := by
  have ha := p.area_pos
  have hh := p.hp
  have hr := p.rp
  have idg : p.gap = (1-p.M)*(p.A*p.h^2) := by
    unfold gap M
    field_simp
  rw [idg]
  constructor
  · have hk := mul_le_mul_of_nonneg_right p.bounds.1 (show 0 ≤ p.A*p.h^2 by positivity)
    apply le_trans _ hk
    unfold X
    apply le_of_eq
    field_simp <;> ring
  · have hk := mul_le_mul_of_nonneg_right p.bounds.2 (show 0 ≤ p.A*p.h^2 by positivity)
    apply le_trans hk
    unfold X
    apply le_of_eq
    field_simp <;> ring

def diskArea (r : ℝ) := volume.real (Metric.closedBall (0 : Plane) r)
lemma disk_pos {r : ℝ} (hr : 0 < r) : 0 < diskArea r := by
  exact ENNReal.toReal_pos (ne_of_gt (Metric.measure_closedBall_pos volume _ hr))
    (isCompact_closedBall (0 : Plane) r).measure_lt_top.ne

theorem absolute (s : ℕ → Pyramid) (lim : Tendsto (fun n => (s n).h) atTop (𝓝 0))
    {D : ℝ} (hD : 0 < D) (diam : ∀ n z, z ∈ (s n).B → ‖z‖ ≤ D) :
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, (s n).gap ≤ C*(s n).h^4) ↔
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ (s n).r) := by
  constructor
  · rintro ⟨C,hC,H⟩
    let B := diskArea (1/D)
    have hB : 0 < B := disk_pos (one_div_pos.mpr hD)
    let c := Real.sqrt (B/(80*C))
    have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
    have eq : 80*C*c^2 = B := by
      unfold c
      rw [Real.sq_sqrt (by positivity)]
      field_simp
    refine ⟨c,hc,?_⟩
    filter_upwards [H, lim.eventually (gt_mem_nhds hc)] with n gn hn
    have hh := (s n).hp
    have hr := (s n).rp
    have low : B ≤ (s n).A :=
      measureReal_mono ((s n).subset_disk hD (diam n)) (s n).compact.measure_lt_top.ne
    have hg := (s n).gap_bounds.1.trans gn
    rw [div_le_iff₀ (by positivity)] at hg
    have hall : B ≤ C*(16*(4*(s n).r^2+(s n).h^2)) := by
      apply low.trans
      apply (mul_le_mul_iff_left₀ (show 0 < (s n).h^4 by positivity)).mp
      linarith
    by_contra! h
    have key : 4*(s n).r^2+(s n).h^2 < 5*c^2 := by
      nlinarith [sq_lt_sq' (by linarith : -c < (s n).r) h,
        sq_lt_sq' (by linarith : -c < (s n).h) (show (s n).h < c from hn)]
    nlinarith [mul_lt_mul_of_pos_left key hC]
  · rintro ⟨c,hc,H⟩
    let B := diskArea (1/c)
    have hB : 0 < B := disk_pos (one_div_pos.mpr hc)
    refine ⟨3*B/(2*c^2),by positivity,?_⟩
    filter_upwards [H] with n hn
    have hh := (s n).hp
    have hr := (s n).rp
    have ha := (s n).area_pos
    have sub : (s n).E ⊆ Metric.closedBall (0 : Plane) (1/c) := by
      intro u hu
      rw [Metric.mem_closedBall, dist_zero_right]
      exact ((s n).radius hu).trans (one_div_le_one_div_of_le hc hn)
    have up : (s n).A ≤ B :=
      measureReal_mono sub (isCompact_closedBall (0 : Plane) (1/c)).measure_lt_top.ne
    calc
      _ ≤ _ := (s n).gap_bounds.2
      _ ≤ 3*B*(s n).h^4/(2*c^2) := by gcongr
      _ = _ := by ring

end Pyramid
end WinterLaw
#print axioms WinterLaw.Pyramid.normal
#print axioms WinterLaw.Pyramid.bounds
#print axioms WinterLaw.Pyramid.relative
#print axioms WinterLaw.Pyramid.absolute
