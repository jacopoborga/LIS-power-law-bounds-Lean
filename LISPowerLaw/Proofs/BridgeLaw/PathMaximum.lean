module

public import Mathlib

/-! The maximum of a continuous path is a continuous, hence measurable, functional of the path. -/

@[expose] public section

open MeasureTheory Set Topology
open scoped unitInterval

namespace LISPowerLaw.Proofs.BridgeLaw

/-- A chosen time at which a continuous path on the compact unit interval attains its maximum. -/
noncomputable def pathMaximumPoint (f : C(I, ℝ)) : I :=
  Classical.choose (isCompact_univ.exists_isMaxOn Set.univ_nonempty f.continuous.continuousOn)

/-- The selected maximum point maximizes the path on the unit interval. -/
theorem pathMaximumPoint_spec (f : C(I, ℝ)) :
    ∀ t : I, f t ≤ f (pathMaximumPoint f) := by
  have h := Classical.choose_spec
    (isCompact_univ.exists_isMaxOn Set.univ_nonempty f.continuous.continuousOn)
  intro t
  exact h.2 (Set.mem_univ t)

/-- The maximum value of a continuous path on the unit interval. -/
noncomputable def pathMaximum (f : C(I, ℝ)) : ℝ := f (pathMaximumPoint f)

/-- The path maximum dominates every value of the path. -/
theorem le_pathMaximum (f : C(I, ℝ)) (t : I) : f t ≤ pathMaximum f :=
  pathMaximumPoint_spec f t

/-- The path maximum changes by at most the uniform distance between two paths. -/
theorem pathMaximum_lipschitz : LipschitzWith 1 (pathMaximum : C(I, ℝ) → ℝ) := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  have hf : pathMaximum f - pathMaximum g ≤ dist f g := by
    have hpoint : f (pathMaximumPoint f) - g (pathMaximumPoint f) ≤ dist f g := by
      have h := ContinuousMap.dist_apply_le_dist (pathMaximumPoint f) (f := f) (g := g)
      rw [Real.dist_eq] at h
      exact (abs_sub_le_iff.mp h).1
    calc
      pathMaximum f - pathMaximum g =
          f (pathMaximumPoint f) - pathMaximum g := rfl
      _ ≤ g (pathMaximumPoint f) + dist f g - pathMaximum g := by linarith
      _ ≤ dist f g := by
        have hgmax := le_pathMaximum g (pathMaximumPoint f)
        dsimp [pathMaximum] at hgmax ⊢
        linarith
  have hg : pathMaximum g - pathMaximum f ≤ dist f g := by
    have hpoint : g (pathMaximumPoint g) - f (pathMaximumPoint g) ≤ dist f g := by
      have h := ContinuousMap.dist_apply_le_dist (pathMaximumPoint g) (f := f) (g := g)
      rw [Real.dist_eq] at h
      have h' : |g (pathMaximumPoint g) - f (pathMaximumPoint g)| ≤ dist f g := by
        simpa only [abs_sub_comm] using h
      exact (abs_sub_le_iff.mp h').1
    calc
      pathMaximum g - pathMaximum f =
          g (pathMaximumPoint g) - pathMaximum f := rfl
      _ ≤ f (pathMaximumPoint g) + dist f g - pathMaximum f := by
        have hd := dist_comm f g
        linarith
      _ ≤ dist f g := by
        have hfmax := le_pathMaximum f (pathMaximumPoint g)
        dsimp [pathMaximum] at hfmax ⊢
        linarith
  have habs : |pathMaximum f - pathMaximum g| ≤ dist f g :=
    abs_le.mpr ⟨by linarith, hf⟩
  simpa [Real.dist_eq] using habs

/-- The maximum-value functional on continuous paths is continuous. -/
theorem continuous_pathMaximum : Continuous (pathMaximum : C(I, ℝ) → ℝ) :=
  pathMaximum_lipschitz.continuous

/-- Adding a linear drift to a continuous path varies its maximum continuously with the drift. -/
theorem continuous_pathMaximum_add_linear (b : C(I, ℝ)) :
    Continuous fun z : ℝ => pathMaximum
      (b + z • (⟨Subtype.val, continuous_subtypeVal⟩ : C(I, ℝ))) := by
  apply continuous_pathMaximum.comp
  exact continuous_const.add (continuous_id.smul continuous_const)

/-- The maximum of a path plus a linear drift is jointly continuous in both inputs. -/
theorem continuous_pathMaximum_add_linear_joint :
    Continuous fun p : C(I, ℝ) × ℝ => pathMaximum
      (p.1 + p.2 • (⟨Subtype.val, continuous_subtypeVal⟩ : C(I, ℝ))) := by
  apply continuous_pathMaximum.comp
  exact continuous_fst.add (continuous_snd.smul continuous_const)
end LISPowerLaw.Proofs.BridgeLaw

end
