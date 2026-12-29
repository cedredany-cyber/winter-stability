module

public import WinterStability.FaceSectors

@[expose] public section

noncomputable section
namespace FaceWinter
open Real Set
open scoped Pointwise RealInnerProductSpace
set_option maxHeartbeats 1500000

lemma slope_interval {p : WinterLaw.Pyramid} {a b d u v y : ℝ} (hy : y ∈ Ioc u v)
    (hu : edge a b d u ∈ p.h • p.E) (hv : edge a b d v ∈ p.h • p.E) :
    edge a b d y ∈ p.h • p.E := by
  apply (slope_test p).mpr
  intro z hz
  have hl := (slope_test p).mp hu z hz
  have hr := (slope_test p).mp hv z hz
  have h₁ := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hy.2)
  have h₂ := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hy.1.le)
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr (hy.1.trans_le hy.2))).mp
  simp [edge,PiLp.inner_apply,Fin.sum_univ_two] at h₁ h₂ ⊢
  linear_combination h₁ + h₂

lemma positive_turn {p : WinterLaw.Pyramid} {a b d c f e v u w : ℝ}
    (hcf : c^2+f^2=1) (hd : 0 < d) (he : 0 < e)
    (hit : edge a b d v = edge c f e w)
    (hv : !₂[p.h/e*c,p.h/e*f] ∈ p.B)
    (hu : edge a b d u ∈ p.h • p.E) (ho : u < v) : w/e ≤ v/d := by
  have hx : a*d-b*v = c*e-f*w := congrArg (fun z : Plane => z 0) hit
  have hy : b*d+a*v = f*e+c*w := congrArg (fun z : Plane => z 1) hit
  have H := slope_bound p hu he hv
  change c*(a*d-b*u) + f*(b*d+a*u) ≤ e at H
  have hn : c*(a*d-b*v) + f*(b*d+a*v) = e := by
    rw [hx,hy]
    linear_combination e*hcf
  have hw : c*(b*d+a*v) - f*(a*d-b*v) = w := by
    rw [hx,hy]
    linear_combination w*hcf
  have hturn : 0 ≤ a*f-b*c := by
    apply (mul_le_mul_iff_right₀ (sub_pos.mpr ho)).mp
    linear_combination H - hn
  rw [div_le_div_iff₀ he hd,← hn,← hw]
  linear_combination (d^2+v^2)*hturn

theorem from_endpoints {ι : Type} (φ d u v : ι → ℝ) (σ : Equiv.Perm ι)
    (pos : ∀ i, 0<d i) (ordered : ∀ i, u i < v i)
    (join : ∀ i, edge (Real.cos (φ i)) (Real.sin (φ i)) (d i) (v i) =
      edge (Real.cos (φ (σ i))) (Real.sin (φ (σ i))) (d (σ i)) (u (σ i)))
    (p : WinterLaw.Pyramid)
    (vertices : ∀ i, !₂[p.h/d i*Real.cos (φ i),p.h/d i*Real.sin (φ i)] ∈ p.B)
    (ends : ∀ i, edge (Real.cos (φ i)) (Real.sin (φ i)) (d i) (v i) ∈ p.h • p.E) :
    (∀ i, u (σ i)/d (σ i) ≤ v i/d i) ∧
    (∀ i, ∀ y ∈ Set.Ioc (u i) (v i), edge (Real.cos (φ i)) (Real.sin (φ i)) (d i) y ∈ p.h • p.E) := by
  have starts (i : ι) : edge (Real.cos (φ i)) (Real.sin (φ i)) (d i) (u i) ∈ p.h • p.E := by
    obtain ⟨j,rfl⟩ := σ.surjective i
    rw [← join]
    exact ends j
  constructor
  · intro i
    exact positive_turn (Real.cos_sq_add_sin_sq _) (pos i) (pos (σ i))
      (join i) (vertices (σ i)) (starts i) (ordered i)
  · intro i y hy
    exact slope_interval hy (starts i) (ends i)
end FaceWinter
#print axioms FaceWinter.slope_interval
#print axioms FaceWinter.positive_turn
#print axioms FaceWinter.from_endpoints
