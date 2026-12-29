module

public import WinterStability.FacePartition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section

noncomputable section
namespace FaceWinter
open Real Set
set_option maxHeartbeats 1500000

def sector (a b d u v : ℝ) : Set Plane :=
  {z | ∃ t ∈ Ioc (0:ℝ) 1, ∃ y ∈ Ioc u v, t • edge a b d y = z}

def onRay (z : Plane) (θ : ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ z 0 = r * Real.cos θ ∧ z 1 = r * Real.sin θ

theorem onRay_unique {β θ ψ : ℝ} {z : Plane}
    (ht : θ ∈ Ioc β (β+2*π)) (hp : ψ ∈ Ioc β (β+2*π))
    (h₁ : onRay z θ) (h₂ : onRay z ψ) : θ = ψ := by
  obtain ⟨r, hr, h₁x, h₁y⟩ := h₁
  obtain ⟨s, hs, h₂x, h₂y⟩ := h₂
  have hn : ∀ t α : ℝ, (t * Real.cos α)^2 + (t * Real.sin α)^2 = t^2 := by
    intro t α
    rw [mul_pow,mul_pow,← mul_add,Real.cos_sq_add_sin_sq,mul_one]
  have hrs : r=s := by
    have e : r^2=s^2 := by
      rw [← hn r θ,← hn s ψ,← h₁x,← h₁y,← h₂x,← h₂y]
    nlinarith
  subst s
  have eq := Real.Angle.cos_sin_inj (mul_left_cancel₀ hr.ne' (h₁x.symm.trans h₂x))
    (mul_left_cancel₀ hr.ne' (h₁y.symm.trans h₂y))
  letI : Fact (0 < 2*π) := ⟨by positivity⟩
  let e := AddCircle.equivIoc (2*π) β
  have h : e.symm ⟨θ,ht⟩ = e.symm ⟨ψ,hp⟩ := eq
  exact congrArg Subtype.val (e.symm.injective h)

theorem onRay_exists {z : Plane} (hz : z ≠ 0) (β : ℝ) :
    ∃ θ ∈ Ioc β (β+2*π), onRay z θ := by
  let w : ℂ := ⟨z 0, z 1⟩
  have hw : w ≠ 0 := by
    intro h
    apply hz
    ext i
    fin_cases i
    · exact congrArg Complex.re h
    · exact congrArg Complex.im h
  letI : Fact (0 < 2*π) := ⟨by positivity⟩
  let e := AddCircle.equivIoc (2*π) β
  let θ := e (w.arg : Real.Angle)
  have he : (θ.val : Real.Angle) = (w.arg : Real.Angle) := e.symm_apply_apply _
  refine ⟨θ.val,θ.property,‖w‖,norm_pos_iff.mpr hw,?_,?_⟩
  · rw [← Real.Angle.cos_coe,he,Real.Angle.cos_coe,Complex.norm_mul_cos_arg]
  · rw [← Real.Angle.sin_coe,he,Real.Angle.sin_coe,Complex.norm_mul_sin_arg]

theorem edge_ray (φ : ℝ) {d : ℝ} (hd : 0 < d) (y : ℝ) :
    onRay (edge (Real.cos φ) (Real.sin φ) d y) (φ+bearing d y) := by
  refine ⟨d * Real.sqrt (1+(y/d)^2), by positivity, ?_, ?_⟩
  · change Real.cos φ*d - Real.sin φ*y = _
    rw [Real.cos_add,bearing,Real.cos_arctan,Real.sin_arctan]
    field_simp
  · change Real.sin φ*d + Real.cos φ*y = _
    rw [Real.sin_add,bearing,Real.cos_arctan,Real.sin_arctan]
    field_simp

theorem sector_bearing {φ d u v : ℝ} {z : Plane} (hd : 0 < d)
    (hz : z ∈ sector (Real.cos φ) (Real.sin φ) d u v) :
    ∃ θ ∈ arc φ d u v, onRay z θ := by
  obtain ⟨t,ht,y,hy,rfl⟩ := hz
  have he : φ + bearing d y ∈ arc φ d u v := by
    exact ⟨add_lt_add_right (Real.arctan_strictMono (div_lt_div_of_pos_right hy.1 hd)) _,
      add_le_add_right (Real.arctan_strictMono.monotone (div_le_div_of_nonneg_right hy.2 hd.le)) _⟩
  obtain ⟨r,hr,hx,hy⟩ := edge_ray φ hd y
  refine ⟨_,he,t*r,mul_pos ht.1 hr,?_,?_⟩
  · simp only [PiLp.smul_apply,smul_eq_mul,hx,mul_assoc]
  · simp only [PiLp.smul_apply,smul_eq_mul,hy,mul_assoc]

lemma bearing_inverse {φ d u v θ : ℝ} (hd : 0 < d) (hθ : θ ∈ arc φ d u v) :
    ∃ y ∈ Ioc u v, θ = φ + bearing d y := by
  obtain ⟨h₁,h₂⟩ := hθ
  unfold bearing at h₁ h₂
  have hu : Real.arctan (u/d) < θ-φ := by linarith
  have hv : θ-φ ≤ Real.arctan (v/d) := by linarith
  have hk : Real.arctan (Real.tan (θ-φ)) = θ-φ :=
    Real.arctan_tan ((Real.neg_pi_div_two_lt_arctan _).trans hu)
      (hv.trans_lt (Real.arctan_lt_pi_div_two _))
  refine ⟨Real.tan (θ-φ) * d,⟨?_,?_⟩,?_⟩
  · rw [← div_lt_iff₀ hd]
    apply Real.arctan_strictMono.lt_iff_lt.mp
    rwa [hk]
  · rw [← le_div_iff₀ hd]
    apply Real.arctan_strictMono.le_iff_le.mp
    rwa [hk]
  · rw [bearing,mul_div_cancel_right₀ _ hd.ne',hk]
    ring

theorem ray_sector {φ d u v θ : ℝ} {z : Plane} (hd : 0 < d)
    (hθ : θ ∈ arc φ d u v) (hz : onRay z θ)
    (bound : Real.cos φ*z 0 + Real.sin φ*z 1 ≤ d) :
    z ∈ sector (Real.cos φ) (Real.sin φ) d u v := by
  obtain ⟨y,hy,rfl⟩ := bearing_inverse hd hθ
  obtain ⟨r,hr,hx,hy'⟩ := hz
  obtain ⟨s,hs,hx',hy''⟩ := edge_ray φ hd y
  have he : (r/s) • edge (Real.cos φ) (Real.sin φ) d y = z := by
    ext i
    fin_cases i
    · change r/s * (edge (Real.cos φ) (Real.sin φ) d y) 0 = z 0
      rw [hx,hx']
      field_simp <;> ring
    · change r/s * (edge (Real.cos φ) (Real.sin φ) d y) 1 = z 1
      rw [hy',hy'']
      field_simp <;> ring
  refine ⟨r/s,⟨div_pos hr hs,?_⟩,y,hy,he⟩
  rw [← he] at bound
  change Real.cos φ*(r/s*(Real.cos φ*d - Real.sin φ*y)) +
    Real.sin φ*(r/s*(Real.sin φ*d + Real.cos φ*y)) ≤ d at bound
  apply (mul_le_mul_iff_right₀ hd).mp
  rw [mul_one]
  apply le_trans _ bound
  apply le_of_eq
  linear_combination -(d*(r/s)) * Real.cos_sq_add_sin_sq φ

end FaceWinter
#print axioms FaceWinter.onRay_unique
#print axioms FaceWinter.onRay_exists
#print axioms FaceWinter.sector_bearing
#print axioms FaceWinter.ray_sector
