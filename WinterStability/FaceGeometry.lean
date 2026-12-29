module

public import WinterStability.FaceWinter
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

noncomputable section
namespace FaceWinter
open Real
open scoped RealInnerProductSpace
set_option maxHeartbeats 1500000

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Space := EuclideanSpace ℝ (Fin 3)

def edge (a b d y : ℝ) : Plane := !₂[a*d-b*y,b*d+a*y]
def ray (a b d : ℝ) : Space := !₂[a,b,-d]
def faceAngle (a b d c f e : ℝ) : ℝ :=
  InnerProductGeometry.angle (ray a b d) (ray c f e)

lemma ray_inner (a b d c f e : ℝ) :
    ⟪ray a b d,ray c f e⟫ = a*c+b*f+d*e := by
  simp [ray, PiLp.inner_apply, Fin.sum_univ_succ]
  ring

lemma ray_norm {a b d : ℝ} (hab : a^2+b^2=1) :
    ‖ray a b d‖ = Real.sqrt (1+d^2) := by
  symm
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ray_inner]
  nlinarith

lemma root_aux {d y s r : ℝ} (hd : 0 < d) (hs : 0 < s) (hr : 0 < r)
    (hs₂ : s^2 = d^2+y^2) (hr₂ : r^2 = 1+s^2) :
    Real.sqrt (1 + (y/(d*r))^2) = s * Real.sqrt (1+d^2)/(d*r) := by
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), div_pow, div_pow, mul_pow s,
    Real.sq_sqrt (by positivity)]
  field_simp
  simp only [mul_pow, hr₂, hs₂]
  ring

lemma matched {a b d c f e v u : ℝ} (hab : a^2+b^2=1) (hcf : c^2+f^2=1)
    (hit : edge a b d v = edge c f e u) :
    d^2+v^2 = e^2+u^2 ∧ (a*c+b*f)*(d^2+v^2) = d*e+v*u := by
  have hx : a*d-b*v = c*e-f*u := congrArg (fun z : Plane => z 0) hit
  have hy : b*d+a*v = f*e+c*u := congrArg (fun z : Plane => z 1) hit
  let x := a*d-b*v
  let y := b*d+a*v
  have h₁ : a*x+b*y=d := by unfold x y; linear_combination d*hab
  have h₂ : a*y-b*x=v := by unfold x y; linear_combination v*hab
  have h₃ : c*x+f*y=e := by unfold x y; rw [hx,hy]; linear_combination e*hcf
  have h₄ : c*y-f*x=u := by unfold x y; rw [hx,hy]; linear_combination u*hcf
  have h₅ : x^2+y^2=d^2+v^2 := by unfold x y; linear_combination (d^2+v^2)*hab
  constructor
  · rw [← h₅]
    unfold x y
    rw [hx,hy]
    linear_combination (e^2+u^2)*hcf
  · rw [← h₅,← h₁,← h₂,← h₃,← h₄]
    ring

lemma angle_aux {d e v u s r m : ℝ} (hd : 0 < d) (he : 0 < e)
    (hs : 0 < s) (hr : 0 < r) (hs₂ : s^2 = d^2+v^2) (hs₃ : s^2=e^2+u^2)
    (hr₂ : r^2 = 1+s^2) (hm : m*s^2 = d*e+v*u) :
    Real.cos (Real.arctan (v/(d*r)) - Real.arctan (u/(e*r))) =
      (m+d*e) / (Real.sqrt (1+d^2)*Real.sqrt (1+e^2)) := by
  rw [Real.cos_sub, Real.cos_arctan, Real.cos_arctan, Real.sin_arctan, Real.sin_arctan,
    root_aux hd hs hr hs₂ hr₂,root_aux he hs hr hs₃ hr₂]
  field_simp
  linear_combination d*e*hr₂ - hm

theorem face_angle {a b d c f e v u : ℝ} (hab : a^2+b^2=1) (hcf : c^2+f^2=1)
    (hd : 0 < d) (he : 0 < e)
    (hit : edge a b d v = edge c f e u)
    (hord : u/e ≤ v/d) :
    faceAngle a b d c f e = tilt d v - tilt e u := by
  obtain ⟨h,h'⟩ := matched hab hcf hit
  let s := Real.sqrt (d^2+v^2)
  let r := Real.sqrt (1+s^2)
  have hs : 0 < s := by unfold s; positivity
  have hr : 0 < r := by unfold r; positivity
  have hs₂ : s^2 = d^2+v^2 := Real.sq_sqrt (by positivity)
  have hs₃ := hs₂.trans h
  have hr₂ : r^2 = 1+s^2 := Real.sq_sqrt (by positivity)
  have hm : (a*c+b*f)*s^2 = d*e+v*u := by rw [hs₂]; exact h'
  unfold faceAngle InnerProductGeometry.angle tilt
  rw [ray_inner, ray_norm hab, ray_norm hcf, ← angle_aux hd he hs hr hs₂ hs₃ hr₂ hm,
    ← hs₂, ← hs₃,Real.arccos_cos]
  · apply sub_nonneg.mpr
    apply Real.arctan_strictMono.monotone
    rw [div_mul_eq_div_div,div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right hord hr.le
  · linarith [Real.arctan_lt_pi_div_two (v/(d*r)),Real.neg_pi_div_two_lt_arctan (u/(e*r))]

end FaceWinter
#print axioms FaceWinter.face_angle
