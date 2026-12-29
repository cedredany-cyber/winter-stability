module

public import WinterStability.AutoCycle
public import WinterStability.JointWinter

@[expose] public section

noncomputable section
namespace AutoWinter
open WinterLaw FixedWinter Real Set
open scoped RealInnerProductSpace
set_option maxHeartbeats 1900000

open scoped Classical

def flat (v : Plane) : FaceWinter.Space := !₂[v 0,v 1,0]

/-- Consecutive rays to actual vertices, including the closing edge. -/
def faceSum (h : ℝ) (n : ℕ) (v : ℕ → Plane) : ℝ :=
  2*π - ∑ k : Fin n, EuclideanGeometry.angle
    (flat (v k.val)) (FaceWinter.apex h) (flat (v (k.val+1)))

namespace Cycle
variable {p : Pyramid} {s : Finset Plane} (c : Cycle p s)

def vertex (k : ℕ) : Plane := c.V ((c.σ^[k]) c.first)

theorem ordered :
    (∃ e : Fin s.card ≃ (↥s), StrictMono (c.φ ∘ e) ∧
      ∀ k, c.vertex k.val = c.V (e k)) ∧
    c.vertex s.card = c.vertex 0 ∧
    Function.Injective (fun k : Fin s.card => c.vertex k.val) ∧
    p.B = convexHull ℝ (range fun k : Fin s.card => c.vertex k.val) := by
  rw [← Fintype.card_coe]
  obtain ⟨e,he,hm⟩ := listing c.φ c.σ c.first c.order
  have eq (k : Fin (Fintype.card (↥s))) : c.vertex k.val = c.V (e k) := by rw [he]; rfl
  refine ⟨⟨e,hm,eq⟩,?_,?_,?_⟩
  · unfold vertex
    rw [listing_closed c.φ c.σ c.first c.order]
    rfl
  · intro j k h
    exact e.injective (c.distinct ((eq j).symm.trans (h.trans (eq k))))
  · rw [c.boundary]
    have hn : (fun k : Fin (Fintype.card (↥s)) => c.vertex k.val) = c.V ∘ e :=
      funext eq
    rw [hn,EquivLike.range_comp]

def defect := faceSum p.h s.card c.vertex

theorem defect_eq : c.defect = p.angularDefect := by
  have hh : p.B = convexHull ℝ (range fun i =>
      (!₂[p.h/c.d i*cos (c.φ i),p.h/c.d i*sin (c.φ i)] : Plane)) := by
    simp_rw [c.coords]
    exact c.boundary
  rw [FaceWinter.primal p c.φ c.d c.σ c.first c.pos c.order hh c.left c.strict]
  have coord (i : ↥s) : flat (c.V i) =
      FaceWinter.base p.h (cos (c.φ i)) (sin (c.φ i)) (c.d i) := by
    rw [← c.coords]
    rfl
  obtain ⟨e,he,_⟩ := listing c.φ c.σ c.first c.order
  unfold defect faceSum FaceWinter.byFaces
  rw [← Fintype.card_coe,← Equiv.sum_comp e]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [he,vertex,vertex,Function.iterate_succ_apply',coord,coord]

end Cycle
end AutoWinter
#print axioms AutoWinter.Cycle.ordered
#print axioms AutoWinter.Cycle.defect_eq
