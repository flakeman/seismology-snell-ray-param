import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace Seismology

/-- Seismic layer interface with positive wave velocities `v1, v2 > 0`. -/
structure LayerInterface where
  v1 : ℝ
  v2 : ℝ
  s1 : ℝ          -- sin(θ₁)
  s2 : ℝ          -- sin(θ₂)
  hv1 : 0 < v1
  hv2 : 0 < v2

/-- Ray parameter `p = sin(θ) / v`. -/
noncomputable def rayParam (s v : ℝ) : ℝ := s / v

/-- Snell's law: `sin(θ₁) / v1 = sin(θ₂) / v2`. -/
def snellLaw (i : LayerInterface) : Prop :=
  rayParam i.s1 i.v1 = rayParam i.s2 i.v2

/-- End-to-end seismic ray-parameter conservation theorem:
Snell's law across two interfaces preserves the ray parameter `sin(θ₁)/v1 = sin(θ₃)/v3`
and yields the exact velocity-ratio relation `s2 = s1 * (v2 / v1)`. -/
theorem snell_ray_parameter_e2e (v1 v2 v3 s1 s2 s3 : ℝ)
    (hv1 : 0 < v1) (hv2 : 0 < v2) (hv3 : 0 < v3)
    (h12 : rayParam s1 v1 = rayParam s2 v2)
    (h23 : rayParam s2 v2 = rayParam s3 v3) :
    rayParam s1 v1 = rayParam s3 v3 ∧ s2 = s1 * (v2 / v1) := by
  constructor
  · exact h12.trans h23
  · dsimp only [rayParam] at h12
    field_simp [ne_of_gt hv1, ne_of_gt hv2] at h12 ⊢
    linarith

#print axioms snell_ray_parameter_e2e

end Seismology
