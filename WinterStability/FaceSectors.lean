module

public import WinterStability.FaceRays
public import WinterStability.WinterHull

@[expose] public section

noncomputable section
namespace FaceWinter
open Real Set
open scoped Pointwise RealInnerProductSpace
set_option maxHeartbeats 1500000

lemma slope_test {z : Plane} (p : WinterLaw.Pyramid) :
    z ∈ p.h • p.E ↔ ∀ b ∈ p.B, ⟪z,b⟫ ≤ p.h := by
  constructor
  · rintro ⟨w,hw,rfl⟩ b hb
    rw [real_inner_smul_left]
    exact mul_le_of_le_one_right p.hp.le (hw b hb)
  intro h
  refine ⟨p.h⁻¹ • z,?_,smul_inv_smul₀ p.hp.ne' _⟩
  intro b hb
  rw [real_inner_smul_left,inv_mul_le_iff₀ p.hp,mul_one]
  exact h b hb

lemma slope_bound {z : Plane} (p : WinterLaw.Pyramid) (hz : z ∈ p.h • p.E)
    {a b d : ℝ} (hd : 0 < d) (hv : !₂[p.h/d*a,p.h/d*b] ∈ p.B) :
    a*z 0 + b*z 1 ≤ d := by
  have H := (slope_test p).mp hz _ hv
  have hh := p.hp
  have he : ⟪z,!₂[p.h/d*a,p.h/d*b]⟫ = p.h/d*(a*z 0 + b*z 1) := by
    simp [PiLp.inner_apply,Fin.sum_univ_two]
    ring
  rw [he,div_mul_eq_mul_div,div_le_iff₀ hd] at H
  exact (mul_le_mul_iff_right₀ hh).mp H

lemma slope_scale {z : Plane} (p : WinterLaw.Pyramid) (hz : z ∈ p.h • p.E)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) : t • z ∈ p.h • p.E := by
  apply (slope_test p).mpr
  intro b hb
  rw [real_inner_smul_left]
  exact (mul_le_mul_of_nonneg_left ((slope_test p).mp hz b hb) ht.1.le).trans
    (mul_le_of_le_one_left p.hp.le ht.2)

lemma onRay_ne_zero {z : Plane} {θ : ℝ} (h : onRay z θ) : z ≠ 0 := by
  rintro rfl
  obtain ⟨r, hr, hx, hy⟩ := h
  change (0:ℝ) = _ at hx hy
  have hc := (mul_eq_zero.mp hx.symm).resolve_left hr.ne'
  have hs := (mul_eq_zero.mp hy.symm).resolve_left hr.ne'
  have ha := Real.cos_sq_add_sin_sq θ
  rw [hc,hs] at ha
  norm_num at ha

theorem sectors {ι : Type} (φ d u v : ι → ℝ) (β : ℝ)
    (pos : ∀ i, 0<d i)
    (sep : Pairwise fun i j =>
      Disjoint (arc (φ i) (d i) (u i) (v i)) (arc (φ j) (d j) (u j) (v j)))
    (cover : (⋃ i, arc (φ i) (d i) (u i) (v i)) = Set.Ioc β (β+2*Real.pi))
    (p : WinterLaw.Pyramid)
    (vertices : ∀ i, !₂[p.h/d i*Real.cos (φ i),p.h/d i*Real.sin (φ i)] ∈ p.B)
    (sides : ∀ i, ∀ y ∈ Set.Ioc (u i) (v i), edge (Real.cos (φ i)) (Real.sin (φ i)) (d i) y ∈ p.h • p.E) :
    Pairwise (fun i j => Disjoint
      (sector (Real.cos (φ i)) (Real.sin (φ i)) (d i) (u i) (v i))
      (sector (Real.cos (φ j)) (Real.sin (φ j)) (d j) (u j) (v j))) ∧
    (⋃ i, sector (Real.cos (φ i)) (Real.sin (φ i)) (d i) (u i) (v i)) =
      (p.h • p.E) \ {0} := by
  have sub (i : ι) : arc (φ i) (d i) (u i) (v i) ⊆ Set.Ioc β (β+2*Real.pi) := by
    rw [← cover]
    exact subset_iUnion (fun j => arc (φ j) (d j) (u j) (v j)) i
  constructor
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro z hzi hzj
    obtain ⟨θ,ht,hr⟩ := sector_bearing (pos i) hzi
    obtain ⟨ψ,hp,hs⟩ := sector_bearing (pos j) hzj
    have eq := onRay_unique (sub i ht) (sub j hp) hr hs
    subst ψ
    exact Set.disjoint_left.mp (sep hij) ht hp
  · ext z
    constructor
    · intro hz
      obtain ⟨i,hi⟩ := mem_iUnion.mp hz
      obtain ⟨θ,_,hr⟩ := sector_bearing (pos i) hi
      refine ⟨?_,onRay_ne_zero hr⟩
      obtain ⟨t,ht,y,hy,rfl⟩ := hi
      exact slope_scale p (sides i y hy) ht
    · rintro ⟨hz,hn⟩
      obtain ⟨θ,hθ,hr⟩ := onRay_exists (show z ≠ 0 from hn) β
      rw [← cover] at hθ
      obtain ⟨i,hi⟩ := mem_iUnion.mp hθ
      exact mem_iUnion.mpr ⟨i,ray_sector (pos i) hi hr (slope_bound p hz (pos i) (vertices i))⟩

end FaceWinter
#print axioms FaceWinter.slope_test
#print axioms FaceWinter.slope_bound
#print axioms FaceWinter.sectors
