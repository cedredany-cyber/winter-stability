module

public import WinterStability.FaceFan
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section

noncomputable section
namespace FaceWinter
open Real MeasureTheory
set_option maxHeartbeats 1500000

def arc (φ d u v : ℝ) : Set ℝ := Set.Ioc (φ+bearing d u) (φ+bearing d v)

theorem angular_cover {ι : Type} [Fintype ι] (φ d u v : ι → ℝ) (β : ℝ)
    (pos : ∀ i, 0<d i) (ordered : ∀ i, u i ≤ v i)
    (sep : Pairwise fun i j =>
      Disjoint (arc (φ i) (d i) (u i) (v i)) (arc (φ j) (d j) (u j) (v j)))
    (cover : (⋃ i, arc (φ i) (d i) (u i) (v i)) = Set.Ioc β (β+2*Real.pi)) :
    ∑ i, (bearing (d i) (v i) - bearing (d i) (u i)) = 2*Real.pi := by
  have hw (i : ι) : volume.real (arc (φ i) (d i) (u i) (v i))
      = bearing (d i) (v i) - bearing (d i) (u i) := by
    have hu : bearing (d i) (u i) ≤ bearing (d i) (v i) :=
      Real.arctan_strictMono.monotone (div_le_div_of_nonneg_right (ordered i) (pos i).le)
    rw [arc, Real.volume_real_Ioc_of_le (add_le_add_right hu _)]
    ring
  have h := measureReal_iUnion_fintype (μ := volume)
    (f := fun i => arc (φ i) (d i) (u i) (v i)) sep
    (fun _ => measurableSet_Ioc) (fun _ => measure_Ioc_lt_top.ne)
  simp_rw [hw] at h
  rw [← h,cover,Real.volume_real_Ioc_of_le (by linarith [Real.pi_pos])]
  ring

theorem fan_partition {ι : Type} [Fintype ι] (φ d u v : ι → ℝ) (σ : Equiv.Perm ι) (β : ℝ)
    (pos : ∀ i, 0<d i) (ordered : ∀ i, u i ≤ v i)
    (join : ∀ i, edge (Real.cos (φ i)) (Real.sin (φ i)) (d i) (v i) =
      edge (Real.cos (φ (σ i))) (Real.sin (φ (σ i))) (d (σ i)) (u (σ i)))
    (turn : ∀ i, u (σ i)/d (σ i) ≤ v i/d i)
    (sep : Pairwise fun i j =>
      Disjoint (arc (φ i) (d i) (u i) (v i)) (arc (φ j) (d j) (u j) (v j)))
    (cover : (⋃ i, arc (φ i) (d i) (u i) (v i)) = Set.Ioc β (β+2*Real.pi))
    {h : ℝ} (hh : 0<h) :
    (∑ i, ∫ y in u i..v i, d i / (Real.sqrt (1 + ((d i)^2+y^2)) *
                                      (1 + Real.sqrt (1 + ((d i)^2+y^2))))) =
    2*Real.pi - ∑ i, EuclideanGeometry.angle
      (base h (Real.cos (φ i)) (Real.sin (φ i)) (d i)) (apex h)
        (base h (Real.cos (φ (σ i))) (Real.sin (φ (σ i))) (d (σ i))) :=
  fan_formula (fun i => Real.cos (φ i)) (fun i => Real.sin (φ i)) d u v σ
    (fun i => Real.cos_sq_add_sin_sq (φ i)) pos join turn
    (angular_cover φ d u v β pos ordered sep cover) hh

end FaceWinter
#print axioms FaceWinter.angular_cover
#print axioms FaceWinter.fan_partition
