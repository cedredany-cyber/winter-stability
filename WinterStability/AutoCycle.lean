module

public import WinterStability.SortAngles
public import WinterStability.PairMeet
public import WinterStability.VertexHull
public import WinterStability.VertexAngles
public import WinterStability.VertexOrient
public import WinterStability.ReduceInput
public import WinterStability.OrbitOrder

@[expose] public section

noncomputable section
namespace AutoWinter
open WinterLaw FixedWinter Real Set
open scoped RealInnerProductSpace
set_option maxHeartbeats 1900000

open scoped Classical

structure Cycle (p : Pyramid) (s : Finset Plane) where
  φ : (↥s) → ℝ
  d : (↥s) → ℝ
  σ : Equiv.Perm (↥s)
  first : ↥s
  V : (↥s) → Plane
  formula : ∀ i, V (σ i) = crossing (i : Plane) (σ i : Plane)
  distinct : Function.Injective V
  contact : ∀ i j : ↥s, ⟪(i : Plane), V j⟫ = 1 ↔ j=i ∨ j=σ i
  boundary : p.B = convexHull ℝ (range V)
  pos : ∀ i, 0 < d i
  coords : ∀ i, (!₂[p.h/d i*cos (φ i),p.h/d i*sin (φ i)] : Plane) = V i
  order : ∀ i, φ (σ i) + (if σ i=first then 2*π else 0) ∈ Ioo (φ i) (φ i+π)
  left : ∀ i k, 0 ≤ FaceWinter.orient φ d i (σ i) k
  strict : ∀ i, 0 < FaceWinter.orient φ d i (σ i) (σ (σ i))

theorem construct (p : Pyramid) {s : Finset Plane} (ha : active s)
    (hn : s.Nonempty) (hB : p.B = region s) : Nonempty (Cycle p s) := by
  letI : Nonempty (↥s) := hn.to_subtype
  have hb : Bornology.IsBounded (region s) := hB ▸ p.bounded
  obtain ⟨θ,σ,f,hr,ho,hg⟩ := sorted ha hb
  let N := fun i : ↥s => (i : Plane)
  have hd (i : ↥s) : 0 < det (N i) (N (σ i)) :=
    ray_det (hr i) (hr (σ i)) (by split_ifs <;> simp) (ho i)
  have ne (i : ↥s) : N (σ i) ≠ N i := by
    intro he
    have H := hd i
    rw [he,det,mul_comm,sub_self] at H
    exact lt_irrefl _ H
  have ne2 (i : ↥s) : N (σ (σ i)) ≠ N i := by
    intro he
    have H := hd (σ i)
    rw [he] at H
    have K := hd i
    unfold det at H K
    nlinarith
  have gap (i : ↥s) : ∀ k ∈ s, ¬ (0 < det (N i) k ∧ 0 < det k (N (σ i))) :=
    fun k hk h => hg i ⟨k,hk⟩ ⟨hd i,h⟩
  let w := fun i => crossing (N i) (N (σ i))
  have hw (i : ↥s) : w i ∈ region s :=
    crossing_mem ha i.property (σ i).property (hd i) (gap i)
  have h1 (i : ↥s) : ⟪N i, w i⟫ = 1 := (crossing_eq (hd i)).1
  have h2 (i : ↥s) : ⟪N (σ i), w i⟫ = 1 := (crossing_eq (hd i)).2
  have hs (i : ↥s) := crossing_strict ha i.property (σ i).property (hd i) (gap i)
  have hwpos (i : ↥s) : 0 < det (w i) (w (σ i)) :=
    side_pos (h2 i) (h1 (σ i)) (h2 (σ i))
      (hs i _ (σ (σ i)).property (ne2 i) (ne (σ i))) (hd (σ i))
  let V := fun i => w (σ.symm i)
  have succ (i : ↥s) : V (σ i) = w i := by simp only [V,σ.symm_apply_apply]
  have dot (i : ↥s) : ⟪N i,V i⟫ = 1 := by simpa [V] using h2 (σ.symm i)
  have dot' (i : ↥s) : ⟪N i,V (σ i)⟫ = 1 := by rw [succ,h1]
  have hp (i : ↥s) : 0 < det (V i) (V (σ i)) := by
    simpa [V] using hwpos (σ.symm i)
  have contact (i j : ↥s) : ⟪N i,V j⟫ = 1 ↔ j=i ∨ j=σ i := by
    constructor
    · intro he
      by_contra! h
      have aux : N i ≠ N (σ.symm j) := by
        intro e
        have k : i = σ.symm j := Subtype.ext e
        exact h.2 (by rw [k,σ.apply_symm_apply])
      have aux' : N i ≠ N (σ (σ.symm j)) := by
        rw [σ.apply_symm_apply]
        exact fun e => h.1 (Subtype.ext e.symm)
      exact (hs (σ.symm j) _ i.property aux aux').ne he
    · rintro (rfl|rfl)
      · exact dot _
      · exact dot' _
  have inj : Function.Injective V := by
    intro i j e
    obtain h|h := (contact i j).mp (by rw [← e,dot])
    · exact h.symm
    · subst j
      have H := hp i
      rw [← e,det,mul_comm,sub_self] at H
      exact False.elim (lt_irrefl _ H)
  have eq : range V = range w := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨_,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨_,succ i⟩
  have hh : p.B = convexHull ℝ (range V) := by
    rw [eq,hB]
    exact hull hb σ w hd hw h1 h2 hwpos
  obtain ⟨φ,ray,order⟩ := lift N w θ σ f hr ho h1 h2 hwpos
  have lt (i : ↥s) : ⟪N i,V (σ (σ i))⟫ < 1 := by
    rw [succ]
    exact hs (σ i) _ i.property (ne i).symm (ne2 i).symm
  obtain ⟨d,pos,coords,left,strict⟩ := to_polar p V N φ σ ray hp dot dot'
    (fun i k => hw (σ.symm k) _ i.property) lt
  exact ⟨⟨φ,d,σ,f,V,succ,inj,contact,hh,pos,coords,order,left,strict⟩⟩

def convertBase (p : Pyramid) (h : ∃ s : Finset Plane, p.B = region s) :
    Cycle p (reduced p h) :=
  Classical.choice (construct p (reduced_spec p h).2.1 (reduced_spec p h).2.2.1
    (reduced_spec p h).1)

end AutoWinter
#print axioms AutoWinter.construct
#print axioms AutoWinter.convertBase
