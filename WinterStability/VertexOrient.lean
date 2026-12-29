module

public import WinterStability.AutoDefs
public import WinterStability.FacePrimal

@[expose] public section

/-! The area of a triangle on a supported, directed edge is a positive
multiple of the slack of its third vertex. Transfer these signs to rays. -/
noncomputable section
open WinterLaw
open scoped RealInnerProductSpace
namespace AutoWinter

private theorem area_slack {a b n : Plane} (z : Plane)
    (ha : ⟪n,a⟫ = 1) (hb : ⟪n,b⟫ = 1) :
    (b 0-a 0)*(z 1-a 1) - (b 1-a 1)*(z 0-a 0) = det a b * (1-⟪n,z⟫) := by
  simp only [SharpExamples.inner2,det] at ha hb ⊢
  linear_combination (z 0*b 1-z 1*b 0)*ha + (a 0*z 1-a 1*z 0)*hb

theorem to_polar {ι : Type} (p : WinterLaw.Pyramid) (A N : ι → Plane)
    (φ : ι → ℝ) (σ : Equiv.Perm ι) (ray : ∀ i, FaceWinter.onRay (A i) (φ i))
    (hp : ∀ i, 0 < det (A i) (A (σ i))) (h1 : ∀ i, ⟪N i, A i⟫=1)
    (h2 : ∀ i, ⟪N i, A (σ i)⟫=1) (hle : ∀ i k, ⟪N i, A k⟫ ≤ 1)
    (hlt : ∀ i, ⟪N i, A (σ (σ i))⟫ < 1) :
    ∃ d : ι → ℝ, (∀ i, 0 < d i) ∧
      (∀ i, (!₂[p.h/d i*Real.cos (φ i),p.h/d i*Real.sin (φ i)] : Plane) = A i) ∧
      (∀ i k, 0 ≤ FaceWinter.orient φ d i (σ i) k) ∧
      (∀ i, 0 < FaceWinter.orient φ d i (σ i) (σ (σ i))) := by
  unfold FaceWinter.onRay at ray
  choose r hr hx hy using ray
  let d := fun i => p.h / r i
  have pos (i : ι) : 0 < d i := div_pos p.hp (hr i)
  have recov (i : ι) : p.h / d i = r i := by
    have hh := p.hp
    have hi := hr i
    unfold d
    field_simp
  have vertex (i : ι) : (!₂[p.h/d i*Real.cos (φ i),p.h/d i*Real.sin (φ i)] : Plane) = A i := by
    rw [recov]
    ext j
    fin_cases j
    · exact (hx i).symm
    · exact (hy i).symm
  have factor (i k : ι) : p.h^2 * FaceWinter.orient φ d i (σ i) k =
      det (A i) (A (σ i)) * (1-⟪N i,A k⟫) * (d i * d (σ i) * d k) := by
    apply (div_eq_iff (mul_pos (mul_pos (pos i) (pos (σ i))) (pos k)).ne').mp
    rw [← area_slack (A k) (h1 i) (h2 i), ← vertex i, ← vertex (σ i), ← vertex k]
    exact (FaceWinter.area_test φ d pos i (σ i) k p.h).symm
  have hh : 0 < p.h^2 := pow_pos p.hp _
  refine ⟨d,pos,vertex,?_,?_⟩
  · intro i k
    apply nonneg_of_mul_nonneg_right _ hh
    rw [factor]
    exact mul_nonneg (mul_nonneg (hp i).le (sub_nonneg.mpr (hle i k)))
      (mul_pos (mul_pos (pos i) (pos (σ i))) (pos k)).le
  · intro i
    apply pos_of_mul_pos_right _ hh.le
    rw [factor]
    exact mul_pos (mul_pos (hp i) (sub_pos.mpr (hlt i)))
      (mul_pos (mul_pos (pos i) (pos (σ i))) (pos (σ (σ i))))

end AutoWinter
#print axioms AutoWinter.to_polar
