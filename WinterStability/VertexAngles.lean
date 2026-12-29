module

public import WinterStability.AutoDefs
public import WinterStability.FacePrimal

@[expose] public section

noncomputable section
namespace AutoWinter
open WinterLaw FixedWinter Real Set
open scoped RealInnerProductSpace
set_option maxHeartbeats 1900000

open FaceWinter

theorem ray_det {a b : WinterLaw.Plane} {α β t : ℝ} (ha : onRay a α) (hb : onRay b β)
    (ht : t=0 ∨ t=2*π) (h : β+t ∈ Ioo α (α+π)) : 0 < det a b := by
  obtain ⟨r,hr,hx,hy⟩ := ha
  obtain ⟨s,hs,hu,hv⟩ := hb
  rw [det,hx,hy,hu,hv]
  convert mul_pos (mul_pos hr hs) (positive_det ht h) using 1
  ring

private lemma edge_order {φ d u v : ℝ} (hd : 0 < d)
    (hp : 0 < det (edge (cos φ) (sin φ) d u) (edge (cos φ) (sin φ) d v)) : u < v := by
  have E : det (edge (cos φ) (sin φ) d u) (edge (cos φ) (sin φ) d v) = d*(v-u) := by
    change (cos φ*d - sin φ*u)*(sin φ*d + cos φ*v) -
      (sin φ*d + cos φ*u)*(cos φ*d - sin φ*v) = _
    linear_combination d*(v-u)*Real.cos_sq_add_sin_sq φ
  rw [E] at hp
  exact sub_pos.mp (pos_of_mul_pos_right hp hd.le)

theorem lift {ι : Type} [DecidableEq ι] (N w : ι → WinterLaw.Plane) (φ : ι → ℝ)
    (σ : Equiv.Perm ι) (first : ι) (ray : ∀ i, onRay (N i) (φ i))
    (order : ∀ i, φ (σ i) + (if σ i=first then 2*π else 0) ∈ Ioo (φ i) (φ i+π))
    (h1 : ∀ i, ⟪N i,w i⟫=1) (h2 : ∀ i, ⟪N (σ i),w i⟫=1)
    (hp : ∀ i, 0 < det (w i) (w (σ i))) :
    ∃ ψ : ι → ℝ, (∀ i, onRay (w (σ.symm i)) (ψ i)) ∧
      ∀ i, ψ (σ i) + (if σ i=first then 2*π else 0) ∈ Ioo (ψ i) (ψ i+π) := by
  unfold onRay at ray
  choose r hr hx hy using ray
  let d := fun i => 1/r i
  have pos (i : ι) : 0 < d i := one_div_pos.mpr (hr i)
  let y := fun (i : ι) (z : WinterLaw.Plane) => cos (φ i)*z 1 - sin (φ i)*z 0
  have eq (i : ι) (z : WinterLaw.Plane) (he : ⟪N i,z⟫ = 1) :
      edge (cos (φ i)) (sin (φ i)) (d i) (y i z) = z := by
    rw [SharpExamples.inner2,hx,hy] at he
    have H : cos (φ i)*z 0 + sin (φ i)*z 1 = d i := by
      apply (eq_div_iff (hr i).ne').mpr
      linear_combination he
    dsimp only [y]
    rw [frame (cos_sq_add_sin_sq (φ i)) H]
    ext k
    fin_cases k <;> rfl
  let u := fun i => y i (w (σ.symm i))
  let v := fun i => y i (w i)
  have ea (i : ι) : edge (cos (φ i)) (sin (φ i)) (d i) (u i) = w (σ.symm i) :=
    eq i _ (by simpa using h2 (σ.symm i))
  have eb (i : ι) : edge (cos (φ i)) (sin (φ i)) (d i) (v i) = w i := eq i _ (h1 i)
  have join (i : ι) : edge (cos (φ i)) (sin (φ i)) (d i) (v i) =
      edge (cos (φ (σ i))) (sin (φ (σ i))) (d (σ i)) (u (σ i)) := by
    rw [eb,ea,σ.symm_apply_apply]
  refine ⟨fun i => φ i + bearing (d i) (u i),fun i => ?_,fun i => ?_⟩
  · have H := edge_ray (φ i) (pos i) (u i)
    rw [ea] at H
    exact H
  have E : φ i + bearing (d i) (v i) =
      φ (σ i) + bearing (d (σ i)) (u (σ i)) + if σ i=first then 2*π else 0 := by
    have h₁ := edge_ray (φ i) (pos i) (v i)
    rw [join i] at h₁
    have h₂ : onRay (edge (Real.cos (φ (σ i))) (Real.sin (φ (σ i))) (d (σ i)) (u (σ i)))
        (φ (σ i) + bearing (d (σ i)) (u (σ i)) + if σ i=first then 2*π else 0) := by
      obtain ⟨r,hr,hx,hy⟩ := edge_ray (φ (σ i)) (pos (σ i)) (u (σ i))
      refine ⟨r,hr,?_,?_⟩
      · split_ifs <;> simp only [Real.cos_add_two_pi,add_zero] <;> exact hx
      · split_ifs <;> simp only [Real.sin_add_two_pi,add_zero] <;> exact hy
    refine onRay_unique (β := φ i - π/2) ?_ ?_ h₁ h₂
    · unfold bearing
      constructor
      · linarith [Real.neg_pi_div_two_lt_arctan (v i/d i)]
      · linarith [Real.arctan_lt_pi_div_two (v i/d i),Real.pi_pos]
    · unfold bearing
      constructor
      · linarith [(order i).1,Real.neg_pi_div_two_lt_arctan (u (σ i)/d (σ i))]
      · linarith [(order i).2,Real.arctan_lt_pi_div_two (u (σ i)/d (σ i))]
  rw [← E]
  have lt : u i < v i := edge_order (φ := φ i) (pos i) (by
    rw [ea,eb]
    simpa using hp (σ.symm i))
  constructor
  · exact add_lt_add_right (Real.arctan_strictMono (div_lt_div_of_pos_right lt (pos i))) _
  · unfold bearing
    linarith [Real.neg_pi_div_two_lt_arctan (u i/d i),Real.arctan_lt_pi_div_two (v i/d i)]

end AutoWinter
#print axioms AutoWinter.ray_det
#print axioms AutoWinter.lift
