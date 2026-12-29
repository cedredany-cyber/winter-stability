module

public import WinterStability.GeometricSides
public import WinterStability.AutoDefs
public import WinterStability.WinterBase

@[expose] public section

noncomputable section
open WinterLaw FixedWinter
open scoped RealInnerProductSpace
namespace AutoWinter

/-- The irredundant normalized constraints, extracted from any presentation. -/
def reduced (p : Pyramid) (hp : ∃ s : Finset Plane, p.B = region s) : Finset Plane :=
  (irredundant hp.choose).choose

theorem reduced_spec (p : Pyramid) (hp : ∃ s : Finset Plane, p.B = region s) :
    p.B = region (reduced p hp) ∧ active (reduced p hp) ∧
    (reduced p hp).Nonempty ∧ (reduced p hp).card = (edges p.B).ncard := by
  have he : p.B = region (reduced p hp) :=
    hp.choose_spec.trans (irredundant hp.choose).choose_spec.1
  have ha : active (reduced p hp) := (irredundant hp.choose).choose_spec.2
  refine ⟨he,ha,?_,?_⟩
  · obtain ⟨D,hD,hbound⟩ := p.bounded.exists_pos_norm_le
    obtain ⟨n,hn,_⟩ := p.support
    by_contra h
    have hz : (D+1) • n ∈ p.B := by
      rw [he]
      intro u hu
      exact (h ⟨u,hu⟩).elim
    have hh := hbound _ hz
    rw [norm_smul,hn,mul_one,Real.norm_eq_abs,abs_of_pos (by linarith)] at hh
    linarith
  · rw [he,edges_eq ha,Set.ncard_coe_finset]

/-- Every input polygon gives a finite normalized presentation. Positive
offsets permit rescaling, and repeated constraints collapse in the image. -/
theorem raw {ι : Type} [Fintype ι] [Nonempty ι] (g : Polygon ι) :
    ∃ s : Finset Plane, g.toPyramid.B = region s := by
  classical
  refine ⟨Finset.univ.image (fun i => (g.offset i)⁻¹ • g.normal i),?_⟩
  ext z
  constructor
  · intro hz v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    rw [real_inner_smul_left,inv_mul_le_iff₀ (g.positive i),mul_one]
    exact hz i
  · intro hz i
    have h := hz _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    rwa [real_inner_smul_left,inv_mul_le_iff₀ (g.positive i),mul_one] at h

end AutoWinter
#print axioms AutoWinter.reduced
#print axioms AutoWinter.reduced_spec
#print axioms AutoWinter.raw
