import Mathlib

/-!
# Euler's theorem in geometry

For any triangle, the distance `d` between the circumcenter and the incenter satisfies
`d² = R (R - 2r)`, where `R` is the circumradius and `r` the inradius.
(In particular `R ≥ 2r`, Euler's inequality.)

The statement uses Mathlib's own `Affine.Simplex.incenter`, `inradius`, `circumcenter` and
`circumradius`, for a triangle in any Euclidean affine space.

Proof. Mathlib defines the incenter as the affine combination of the vertices with weights
proportional to the inverse heights `1 / hᵢ`, and the inradius as `1 / ∑ 1 / hᵢ`. By the sine
rule, each height satisfies `2 R hᵢ = (product of the two sides at vertex i)`. The squared
distance from an affine combination to the circumcenter is
`∑ wᵢ R² - ∑_{i<j} wᵢ wⱼ |pᵢ pⱼ|²`, and the identity reduces to algebra.

Mathlib's `docs/1000.yaml` lists Euler's theorem in geometry without a formalization.
-/

namespace FirstProofs

open EuclideanGeometry Affine Affine.Simplex Finset

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- **Euler's theorem in geometry**: `OI² = R (R - 2r)`. -/
theorem dist_incenter_circumcenter_sq (t : Triangle ℝ P) :
    dist t.incenter t.circumcenter ^ 2 = t.circumradius * (t.circumradius - 2 * t.inradius) := by
  have hne : ∀ i j : Fin 3, i ≠ j → 0 < dist (t.points i) (t.points j) :=
    fun i j h => dist_pos.mpr (t.independent.injective.ne h)
  have hR : 0 < t.circumradius := t.circumradius_pos
  -- sine rule: the sine of the angle at `i₂` is the opposite side over `2R`
  have sine : ∀ {i₁ i₂ i₃ : Fin 3}, i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
      Real.sin (∠ (t.points i₁) (t.points i₂) (t.points i₃)) =
        dist (t.points i₁) (t.points i₃) / (2 * t.circumradius) := by
    intro i₁ i₂ i₃ h₁₂ h₁₃ h₂₃
    have L := t.dist_div_sin_angle_eq_two_mul_circumradius h₁₂ h₁₃ h₂₃
    have hs : Real.sin (∠ (t.points i₁) (t.points i₂) (t.points i₃)) ≠ 0 := by
      intro h
      rw [h, div_zero] at L
      linarith
    rw [eq_div_iff (by positivity), ← L]
    field_simp
  -- each height times `2R` is the product of the two sides at that vertex
  have height : ∀ {i₁ i₂ i₃ : Fin 3}, i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
      t.height i₁ = dist (t.points i₁) (t.points i₃) * dist (t.points i₁) (t.points i₂) /
        (2 * t.circumradius) := by
    intro i₁ i₂ i₃ h₁₂ h₁₃ h₂₃
    rw [t.height_eq_sin_mul_dist h₁₂ h₁₃ h₂₃, sine h₁₂ h₁₃ h₂₃]
    ring
  have h0 := height (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by decide)
  have h1 := height (i₁ := 1) (i₂ := 0) (i₃ := 2) (by decide) (by decide) (by decide)
  have h2 := height (i₁ := 2) (i₂ := 0) (i₃ := 1) (by decide) (by decide) (by decide)
  -- Mathlib's incenter weights and inradius, in terms of the heights
  have hu : ∀ i, t.excenterWeightsUnnorm ∅ i = (t.height i)⁻¹ := fun i => by
    simp [excenterWeightsUnnorm]
  have hS : ∑ i, t.excenterWeightsUnnorm ∅ i =
      (t.height 0)⁻¹ + (t.height 1)⁻¹ + (t.height 2)⁻¹ := by
    simp [Fin.sum_univ_three, hu]
  have hSpos : 0 < (t.height 0)⁻¹ + (t.height 1)⁻¹ + (t.height 2)⁻¹ := by
    have := t.height_pos 0
    have := t.height_pos 1
    have := t.height_pos 2
    positivity
  have hw : ∀ i, t.excenterWeights ∅ i =
      ((t.height 0)⁻¹ + (t.height 1)⁻¹ + (t.height 2)⁻¹)⁻¹ * (t.height i)⁻¹ := fun i => by
    simp only [excenterWeights, Pi.smul_apply, smul_eq_mul]
    rw [hS, hu]
  have hsum1 : ∑ i, t.excenterWeights ∅ i = 1 := by
    rw [Fin.sum_univ_three, hw, hw, hw, ← mul_add, ← mul_add, inv_mul_cancel₀ hSpos.ne']
  -- the squared distance from an affine combination to the circumcenter
  rw [t.incenter_eq_affineCombination, dist_affineCombination_const_sq _ _ hsum1,
    inradius_eq_abs_inv_sum, hS, abs_of_pos (inv_pos.mpr hSpos)]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    dist_circumcenter_eq_circumradius, dist_self, hw]
  rw [h0, h1, h2, dist_comm (t.points 1) (t.points 0), dist_comm (t.points 2) (t.points 0),
    dist_comm (t.points 2) (t.points 1)]
  have ha := hne 1 2 (by decide)
  have hb := hne 0 2 (by decide)
  have hc := hne 0 1 (by decide)
  generalize dist (t.points 1) (t.points 2) = a at *
  generalize dist (t.points 0) (t.points 2) = b at *
  generalize dist (t.points 0) (t.points 1) = c at *
  generalize t.circumradius = R at *
  field_simp
  ring

/-- **Euler's inequality**: `R ≥ 2r`. -/
theorem two_mul_inradius_le_circumradius (t : Triangle ℝ P) :
    2 * t.inradius ≤ t.circumradius := by
  have h := dist_incenter_circumcenter_sq t
  have hR := t.circumradius_pos
  nlinarith [sq_nonneg (dist t.incenter t.circumcenter)]

end FirstProofs
