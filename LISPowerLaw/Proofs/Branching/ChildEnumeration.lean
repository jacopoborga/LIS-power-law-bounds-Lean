module

public import LISPowerLaw.Proofs.Branching.ChildMinima
public import LISPowerLaw.Proofs.ExcursionRegularity.Split
public import LISPowerLaw.Proofs.ExcursionRegularity.Density
public import LISPowerLaw.Proofs.Regularity.RationalLocalMinima

/-! Measurable enumeration of distinct minima through canonical rational intervals. -/

@[expose] public section

namespace LISPowerLaw.Proofs.Branching

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open Classical
open scoped unitInterval ENNReal NNReal
/-- The least-interval selector for a rational interval. -/
noncomputable def ratIntervalMinimumSelector (j : ℕ) : C(I, ℝ) → I :=
  Classical.choose (LISPowerLaw.Proofs.CellMeasurability.exists_measurable_ratIntervalMin j)

/-- Rational intervals that select a unique minimum for the first time enumerate distinct
child minima without duplicate intervals for the same point. -/
def canonicalChildMinimumIndex (f : C(I, ℝ)) (j : ℕ) : Prop :=
  ratIntervalMinimumSelector j f ∈ Set.Ioo (0 : I) 1 ∧
    IsUniqueMinOn f (ratInterval j).1 (ratInterval j).2 (ratIntervalMinimumSelector j f) ∧
    ∀ i < j, ¬ IsUniqueMinOn f (ratInterval i).1 (ratInterval i).2
      (ratIntervalMinimumSelector j f)
/-- Every point that is a unique minimum on some rational interval has exactly one canonical
interval index, namely the least such interval. -/
theorem exists_canonicalChildMinimumIndex {f : C(I, ℝ)} {m : I}
    (hm : m ∈ Set.Ioo (0 : I) 1)
    (hex : ∃ j, IsUniqueMinOn f (ratInterval j).1 (ratInterval j).2 m) :
    ∃ j, canonicalChildMinimumIndex f j ∧ ratIntervalMinimumSelector j f = m := by
  let j := Nat.find hex
  have hsel : ratIntervalMinimumSelector j f = m :=
    (Classical.choose_spec
      (LISPowerLaw.Proofs.CellMeasurability.exists_measurable_ratIntervalMin j)).2.2 f m
      (Nat.find_spec hex)
  refine ⟨j, ?_, hsel⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa [hsel] using hm
  · simpa [canonicalChildMinimumIndex, hsel] using (Nat.find_spec hex)
  · intro i hij hi
    apply Nat.find_min hex hij
    simpa [hsel] using hi
/-- Infinitely many points that are unique minima on rational intervals give infinitely many
canonical interval indices. -/
theorem infinite_canonicalChildMinimumIndex_of_infinite_uniqueMinPoints {f : C(I, ℝ)}
    (hpoints : {m : I | m ∈ Set.Ioo (0 : I) 1 ∧
      ∃ j, IsUniqueMinOn f (ratInterval j).1 (ratInterval j).2 m}.Infinite) :
    {j : ℕ | canonicalChildMinimumIndex f j}.Infinite := by
  classical
  by_contra hnot
  have hfinite : {j : ℕ | canonicalChildMinimumIndex f j}.Finite := Set.not_infinite.mp hnot
  let g : ℕ → I := fun j => ratIntervalMinimumSelector j f
  have himage : (g '' {j : ℕ | canonicalChildMinimumIndex f j}).Finite :=
    hfinite.image g
  have hpoints_sub : {m : I | m ∈ Set.Ioo (0 : I) 1 ∧
      ∃ j, IsUniqueMinOn f (ratInterval j).1 (ratInterval j).2 m} ⊆
      g '' {j : ℕ | canonicalChildMinimumIndex f j} := by
    intro m hm
    obtain ⟨hmI, j, hj⟩ := hm
    obtain ⟨j', hj', heq⟩ := exists_canonicalChildMinimumIndex hmI ⟨j, hj⟩
    exact ⟨j', hj', by simpa [g] using heq⟩
  exact hpoints (himage.subset hpoints_sub)

/-- A dense set meets every infinite open set infinitely often in the unit interval. -/
theorem dense_infinite_inter_of_isOpen {s u : Set I} (hs : Dense s) (hu : IsOpen u)
    (huInf : u.Infinite) : (s ∩ u).Infinite := by
  classical
  by_contra hnot
  have hfinite : (s ∩ u).Finite := Set.not_infinite.mp hnot
  have hopen : IsOpen (u \ (s ∩ u)) := hu.inter hfinite.isClosed.isOpen_compl
  have hne : (u \ (s ∩ u)).Nonempty := by
    by_contra hne
    have hsub : u ⊆ s ∩ u := by
      intro x hx
      by_contra hxnot
      exact hne ⟨x, hx, hxnot⟩
    exact huInf (hfinite.subset hsub)
  obtain ⟨x, hxS, hxOpen⟩ := hs.exists_mem_open hopen hne
  exact hxOpen.2 ⟨hxS, hxOpen.1⟩
/-- Strict local minima also survive the affine time change and positive vertical rescaling. -/
theorem exists_strictLocalMin_subExcursion_of_exists_strictLocalMin
    {f : C(I, ℝ)} {a c : I} (hac : a < c) (h : ℝ) (u : I)
    (hstrict : ∃ ε : ℝ, 0 < ε ∧ ∀ x : I,
      dist (x : ℝ) ((1 - (u : ℝ)) * a + u * c) < ε →
        x ≠ ⟨(1 - (u : ℝ)) * a + u * c, by
          have ha0 := a.2.1
          have ha1 := a.2.2
          have hc0 := c.2.1
          have hc1 := c.2.2
          have hu0 := u.2.1
          have hu1 := u.2.2
          constructor <;> nlinarith⟩ →
          f ⟨(1 - (u : ℝ)) * a + u * c, by
            have ha0 := a.2.1
            have ha1 := a.2.2
            have hc0 := c.2.1
            have hc1 := c.2.2
            have hu0 := u.2.1
            have hu1 := u.2.2
            constructor <;> nlinarith⟩ < f x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : I,
      dist (v : ℝ) (u : ℝ) < δ → v ≠ u →
        LISPowerLaw.subExcursion f a c hac h u <
          LISPowerLaw.subExcursion f a c hac h v := by
  let affine : I → I := fun v => ⟨(1 - (v : ℝ)) * a + v * c, by
    have ha0 := a.2.1
    have ha1 := a.2.2
    have hc0 := c.2.1
    have hc1 := c.2.2
    have hv0 := v.2.1
    have hv1 := v.2.2
    constructor <;> nlinarith⟩
  have haff : Continuous affine := by
    apply Continuous.subtype_mk
    change Continuous fun v : I => (1 - (v : ℝ)) * a + v * c
    fun_prop
  have hacR : (a : ℝ) < c := by exact_mod_cast hac
  have hd : 0 < Real.sqrt ((c : ℝ) - a) := Real.sqrt_pos.2 (by linarith)
  obtain ⟨ε, hε, hparent⟩ := hstrict
  have hnear : ∀ᶠ v : I in 𝓝 u,
      dist (affine v : ℝ) (affine u : ℝ) < ε := by
    exact haff.continuousAt.eventually (Metric.ball_mem_nhds _ hε)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨δ, hδ, ?_⟩
  intro v hv hne
  have hdist : dist (affine v : ℝ) (affine u : ℝ) < ε := by
    have hv' : dist v u < δ := by
      simpa only [show dist v u = dist (v : ℝ) (u : ℝ) from rfl] using hv
    exact hball hv'
  have hafne : affine v ≠ affine u := by
    intro heq
    have heqR : (affine v : ℝ) = affine u := congrArg Subtype.val heq
    apply hne
    apply Subtype.ext
    dsimp [affine] at heqR ⊢
    exact (mul_left_cancel₀ (sub_ne_zero.mpr hacR.ne)) (by nlinarith [heqR])
  have hparent' := hparent (affine v) hdist hafne
  change (f (affine u) - h) / Real.sqrt ((c : ℝ) - a) <
      (f (affine v) - h) / Real.sqrt ((c : ℝ) - a)
  exact (div_lt_div_iff_of_pos_right hd).2 (by linarith)

/-- A strict interior minimum is the unique minimum on some indexed rational interval. -/
theorem exists_ratInterval_uniqueMin_of_strictInteriorPoint {f : I → ℝ} {m : I}
    (hm0 : 0 < (m : ℝ)) (hm1 : (m : ℝ) < 1)
    (hstrict : ∃ ε : ℝ, 0 < ε ∧ ∀ u : I,
      dist (u : ℝ) (m : ℝ) < ε → u ≠ m → f m < f u) :
    ∃ j : ℕ, IsUniqueMinOn f (ratInterval j).1 (ratInterval j).2 m := by
  obtain ⟨ε, hε, hlocal⟩ := hstrict
  let p₀ : ℝ := max 0 ((m : ℝ) - ε / 2)
  let q₀ : ℝ := min 1 ((m : ℝ) + ε / 2)
  have hp₀m : p₀ < (m : ℝ) := by
    dsimp [p₀]
    exact max_lt hm0 (by linarith)
  have hmq₀ : (m : ℝ) < q₀ := by
    dsimp [q₀]
    exact lt_min hm1 (by linarith)
  obtain ⟨p, hp₀, hpm⟩ := exists_rat_btwn hp₀m
  obtain ⟨q, hmq, hq₀⟩ := exists_rat_btwn hmq₀
  obtain ⟨j, hrat⟩ : ∃ j, ratInterval j = (p, q) :=
    ⟨(Denumerable.eqv (ℚ × ℚ)) (p, q), by
      unfold ratInterval
      exact Denumerable.ofNat_encode (α := ℚ × ℚ) (p, q)⟩
  refine ⟨j, ?_⟩
  rw [hrat]
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast hpm
  · exact_mod_cast hmq
  · intro t hpt htq htm
    apply hlocal t
    · have hpLower : (m : ℝ) - ε / 2 < (p : ℝ) := by
        have hle : (m : ℝ) - ε / 2 ≤ p₀ := le_max_right _ _
        exact lt_of_le_of_lt hle (by exact_mod_cast hp₀)
      have hqUpper : (q : ℝ) < (m : ℝ) + ε / 2 := by
        have hle : q₀ ≤ (m : ℝ) + ε / 2 := min_le_right _ _
        exact lt_of_lt_of_le (by exact_mod_cast hq₀) hle
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    · exact htm

/-- Every strict parent minimum corresponding to an interior child coordinate yields a unique
rational-interval minimum of the sub-excursion. -/
theorem exists_ratInterval_uniqueMin_subExcursion_of_parentStrict
    {f : C(I, ℝ)} {a c : I} (hac : a < c) (h : ℝ) (u : I)
    (hu : u ∈ Set.Ioo (0 : I) 1)
    (hstrict : ∃ ε : ℝ, 0 < ε ∧ ∀ x : I,
      dist (x : ℝ) ((1 - (u : ℝ)) * a + u * c) < ε →
        x ≠ ⟨(1 - (u : ℝ)) * a + u * c, by
          have ha0 := a.2.1
          have ha1 := a.2.2
          have hc0 := c.2.1
          have hc1 := c.2.2
          have hu0 := u.2.1
          have hu1 := u.2.2
          constructor <;> nlinarith⟩ →
          f ⟨(1 - (u : ℝ)) * a + u * c, by
            have ha0 := a.2.1
            have ha1 := a.2.2
            have hc0 := c.2.1
            have hc1 := c.2.2
            have hu0 := u.2.1
            have hu1 := u.2.2
            constructor <;> nlinarith⟩ < f x) :
    ∃ j : ℕ, IsUniqueMinOn (LISPowerLaw.subExcursion f a c hac h)
      (ratInterval j).1 (ratInterval j).2 u := by
  have hu0 : 0 < (u : ℝ) := by exact_mod_cast hu.1
  have hu1 : (u : ℝ) < 1 := by exact_mod_cast hu.2
  have hchildStrict :=
    exists_strictLocalMin_subExcursion_of_exists_strictLocalMin hac h u hstrict
  exact exists_ratInterval_uniqueMin_of_strictInteriorPoint hu0 hu1 hchildStrict

/-- A dense set of parent local minima gives infinitely many distinct unique minima of the
sub-excursion on every nonempty open cell. -/
theorem infinite_uniqueMinPoints_subExcursion_of_dense_localMin
    {f : C(I, ℝ)} {a c : I} (hac : a < c) (h : ℝ)
    (hdense : Dense {x : I | IsLocalMin (fun t : I => f t) x})
    (hstrict : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima f) :
    {u : I | u ∈ Set.Ioo (0 : I) 1 ∧
      ∃ j, IsUniqueMinOn (LISPowerLaw.subExcursion f a c hac h)
        (ratInterval j).1 (ratInterval j).2 u}.Infinite := by
  classical
  let S : Set I := {x : I | IsLocalMin (fun t : I => f t) x} ∩ Set.Ioo a c
  have hS : S.Infinite := by
    apply dense_infinite_inter_of_isOpen hdense isOpen_Ioo
    exact Set.Ioo_infinite (show a < c by exact hac)
  have hacR : (a : ℝ) < c := by exact_mod_cast hac
  let D := {x : I // x ∈ S}
  let param : D → I := fun x =>
    Classical.choose (LISPowerLaw.Proofs.ExcursionRegularity.exists_affineIntervalParam_eq
      a c x.1 hacR (le_of_lt x.2.2.1) x.2.2.2.le)
  have hparam (x : D) :
      LISPowerLaw.Proofs.ExcursionRegularity.affineIntervalParam a c (param x) = x.1 :=
    Classical.choose_spec (LISPowerLaw.Proofs.ExcursionRegularity.exists_affineIntervalParam_eq
      a c x.1 hacR (le_of_lt x.2.2.1) x.2.2.2.le)
  have hparamInj : Function.Injective param := by
    intro x y hxy
    apply Subtype.ext
    calc
      x.1 = LISPowerLaw.Proofs.ExcursionRegularity.affineIntervalParam a c (param x) :=
        (hparam x).symm
      _ = LISPowerLaw.Proofs.ExcursionRegularity.affineIntervalParam a c (param y) :=
        congrArg (LISPowerLaw.Proofs.ExcursionRegularity.affineIntervalParam a c) hxy
      _ = y.1 := hparam y
  have hrange : (Set.range param).Infinite := by
    have hD : Infinite D := Set.infinite_coe_iff.mpr hS
    exact Set.infinite_range_iff hparamInj |>.2 hD
  have hsubset : Set.range param ⊆
      {u : I | u ∈ Set.Ioo (0 : I) 1 ∧
        ∃ j, IsUniqueMinOn (LISPowerLaw.subExcursion f a c hac h)
          (ratInterval j).1 (ratInterval j).2 u} := by
    rintro u ⟨x, rfl⟩
    have hxS := x.2
    have hxLocal := hxS.1
    have hxCell := hxS.2
    have hx0 : 0 < (x.1 : ℝ) := by
      exact lt_of_le_of_lt a.2.1 (by exact_mod_cast hxCell.1)
    have hx1 : (x.1 : ℝ) < 1 := by
      exact lt_of_lt_of_le (by exact_mod_cast hxCell.2) c.2.2
    obtain ⟨ε, hε, hparent⟩ := hstrict.1 x.1 hx0 hx1 hxLocal
    have huCell : param x ∈ Set.Ioo (0 : I) 1 := by
      have hval := congrArg Subtype.val (hparam x)
      change (0 : ℝ) < (param x : ℝ) ∧ (param x : ℝ) < 1
      constructor <;> dsimp [LISPowerLaw.Proofs.ExcursionRegularity.affineIntervalParam] at hval
      · have hxa : (a : ℝ) < (x.1 : ℝ) := by exact_mod_cast hxCell.1
        nlinarith [param x |>.property.1]
      · have hxc : (x.1 : ℝ) < c := by exact_mod_cast hxCell.2
        nlinarith [param x |>.property.2]
    have hcenter :
        (⟨(1 - (param x : ℝ)) * a + param x * c, by
          have ha0 := a.2.1
          have ha1 := a.2.2
          have hc0 := c.2.1
          have hc1 := c.2.2
          have hu0 := (param x).2.1
          have hu1 := (param x).2.2
          constructor <;> nlinarith⟩ : I) = x.1 := hparam x
    have hcenterR : (1 - (param x : ℝ)) * a + param x * c = (x.1 : ℝ) :=
      congrArg Subtype.val hcenter
    have hstrictParam : ∃ ε : ℝ, 0 < ε ∧ ∀ z : I,
        dist (z : ℝ) ((1 - (param x : ℝ)) * a + param x * c) < ε →
          z ≠ ⟨(1 - (param x : ℝ)) * a + param x * c, by
            have ha0 := a.2.1
            have ha1 := a.2.2
            have hc0 := c.2.1
            have hc1 := c.2.2
            have hu0 := (param x).2.1
            have hu1 := (param x).2.2
            constructor <;> nlinarith⟩ →
          f ⟨(1 - (param x : ℝ)) * a + param x * c, by
            have ha0 := a.2.1
            have ha1 := a.2.2
            have hc0 := c.2.1
            have hc1 := c.2.2
            have hu0 := (param x).2.1
            have hu1 := (param x).2.2
            constructor <;> nlinarith⟩ < f z := by
      refine ⟨ε, hε, ?_⟩
      intro z hz hne
      have hz' : dist (z : ℝ) (x.1 : ℝ) < ε := by
        simpa only [hcenterR] using hz
      have hne' : z ≠ x.1 := by
        intro hzEq
        apply hne
        calc
          z = x.1 := hzEq
          _ = ⟨(1 - (param x : ℝ)) * a + param x * c, by
            have ha0 := a.2.1
            have ha1 := a.2.2
            have hc0 := c.2.1
            have hc1 := c.2.2
            have hu0 := (param x).2.1
            have hu1 := (param x).2.2
            constructor <;> nlinarith⟩ := hcenter.symm
      have hval := hparent z hz' hne'
      simpa only [hcenterR] using hval
    exact ⟨huCell, exists_ratInterval_uniqueMin_subExcursion_of_parentStrict
      hac h (param x) huCell hstrictParam⟩
  exact hrange.mono hsubset

/-- The canonical rational-interval index set of a sub-excursion is infinite whenever its parent
has dense local minima and strict interior local minima. -/
theorem infinite_canonicalChildMinimumIndex_subExcursion_of_dense_localMin
    {f : C(I, ℝ)} {a c : I} (hac : a < c) (h : ℝ)
    (hdense : Dense {x : I | IsLocalMin (fun t : I => f t) x})
    (hstrict : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima f) :
    {j : ℕ | canonicalChildMinimumIndex
      (⟨LISPowerLaw.subExcursion f a c hac h,
        LISPowerLaw.Proofs.Branching.continuous_subExcursion_path f a c hac h⟩ : C(I, ℝ)) j}.Infinite := by
  apply infinite_canonicalChildMinimumIndex_of_infinite_uniqueMinPoints
  exact infinite_uniqueMinPoints_subExcursion_of_dense_localMin hac h hdense hstrict
/-- A local minimum of a sub-excursion at an interior coordinate maps back to a local minimum
of the parent path inside the affine cell. -/
theorem isLocalMin_parent_of_isLocalMin_subExcursion
    {f : C(I, ℝ)} {a c : I} (hac : a < c) (h : ℝ) (u : I)
    (hu : u ∈ Set.Ioo (0 : I) 1)
    (hchild : IsLocalMin (LISPowerLaw.subExcursion f a c hac h) u) :
    IsLocalMin (fun x : I => f x)
      (LISPowerLaw.Proofs.ExcursionRegularity.affineIntervalParam a c u) := by
  let m := LISPowerLaw.Proofs.ExcursionRegularity.affineIntervalParam a c u
  let D : ℝ := (c : ℝ) - a
  have hacR : (a : ℝ) < c := by exact_mod_cast hac
  have hD : 0 < D := by dsimp [D]; linarith
  have hu0 : 0 < (u : ℝ) := by exact_mod_cast hu.1
  have hu1 : (u : ℝ) < 1 := by exact_mod_cast hu.2
  have hma : (a : ℝ) < (m : ℝ) := by
    change (a : ℝ) < (1 - (u : ℝ)) * a + u * c
    nlinarith [mul_pos hu0 hD]
  have hmc : (m : ℝ) < c := by
    change (1 - (u : ℝ)) * a + u * c < c
    nlinarith [mul_pos (sub_pos.mpr hu1) hD]
  change ∀ᶠ v : I in 𝓝 u,
    (LISPowerLaw.subExcursion f a c hac h) u ≤
      (LISPowerLaw.subExcursion f a c hac h) v at hchild
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hchild
  let δ : ℝ := min ((m : ℝ) - a) (min ((c : ℝ) - m) (r * D)) / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hd : 0 < Real.sqrt D := Real.sqrt_pos.2 hD
  change ∀ᶠ x : I in 𝓝 m, f m ≤ f x
  filter_upwards [Metric.ball_mem_nhds m hδ] with x hx
  have hxSub : dist x m < δ := by
    simpa only [Metric.mem_ball] using hx
  have hxReal : dist (x : ℝ) (m : ℝ) < δ := by
    simpa only [show dist x m = dist (x : ℝ) (m : ℝ) from rfl] using hxSub
  have hxAbs : |(x : ℝ) - (m : ℝ)| < δ := by
    simpa only [Real.dist_eq] using hxReal
  have hδa : δ ≤ ((m : ℝ) - a) / 2 := by
    dsimp [δ]
    have hmin : min ((m : ℝ) - a) (min ((c : ℝ) - m) (r * D)) ≤ (m : ℝ) - a :=
      min_le_left _ _
    nlinarith
  have hδc : δ ≤ ((c : ℝ) - m) / 2 := by
    dsimp [δ]
    have hmin : min ((m : ℝ) - a) (min ((c : ℝ) - m) (r * D)) ≤ (c : ℝ) - m :=
      (min_le_right _ _).trans (min_le_left _ _)
    nlinarith
  have hxA : (a : ℝ) < x := by
    have hxlower : (m : ℝ) - δ < x := by rw [abs_lt] at hxAbs; linarith
    linarith
  have hxC : (x : ℝ) < c := by
    have hxupper : (x : ℝ) < (m : ℝ) + δ := by rw [abs_lt] at hxAbs; linarith
    linarith
  obtain ⟨v, hv⟩ :=
    LISPowerLaw.Proofs.ExcursionRegularity.exists_affineIntervalParam_eq
      a c x hacR (le_of_lt hxA) (le_of_lt hxC)
  have hvR : (1 - (v : ℝ)) * a + v * c = (x : ℝ) := congrArg Subtype.val hv
  have hmR : (1 - (u : ℝ)) * a + u * c = (m : ℝ) := rfl
  have hlin : ((v : ℝ) - u) * D = (x : ℝ) - (m : ℝ) := by
    dsimp [D]
    rw [← hvR, ← hmR]
    ring
  have habsEq : |(v : ℝ) - u| * D = |(x : ℝ) - (m : ℝ)| := by
    rw [← abs_of_pos hD, ← abs_mul, hlin]
  have hprod : |(v : ℝ) - u| * D < r * D := by
    calc
      |(v : ℝ) - u| * D = |(x : ℝ) - (m : ℝ)| := habsEq
      _ < δ := hxAbs
      _ ≤ r * D := by
        have hmin : min ((m : ℝ) - a) (min ((c : ℝ) - m) (r * D)) ≤ r * D :=
          (min_le_right _ _).trans (min_le_right _ _)
        dsimp [δ]
        nlinarith
  have hclose : |(v : ℝ) - u| < r := by
    by_contra hnot
    have hle : r ≤ |(v : ℝ) - u| := le_of_not_gt hnot
    have hnonneg := mul_nonneg (sub_nonneg.mpr hle) hD.le
    nlinarith
  have hvball : v ∈ Metric.ball u r := by
    change dist v u < r
    simpa only [show dist v u = |(v : ℝ) - u| from rfl] using hclose
  have hchildVal := hball hvball
  have hparentVal : (f m - h) / Real.sqrt D ≤ (f x - h) / Real.sqrt D := by
    change (f m - h) / Real.sqrt D ≤
      (f (LISPowerLaw.Proofs.ExcursionRegularity.affineIntervalParam a c v) - h) /
        Real.sqrt D at hchildVal
    rw [hv] at hchildVal
    exact hchildVal
  have := (div_le_div_iff_of_pos_right hd).mp hparentVal
  linarith

/-- A unique child minimum on an interior rational interval maps to a parent local minimum. -/
theorem isLocalMin_parent_of_isUniqueMinOn_subExcursion
    {f : C(I, ℝ)} {a c : I} (hac : a < c) (h : ℝ) {j : ℕ} {u : I}
    (hu : u ∈ Set.Ioo (0 : I) 1)
    (huniq : IsUniqueMinOn (LISPowerLaw.subExcursion f a c hac h)
      (ratInterval j).1 (ratInterval j).2 u) :
    IsLocalMin (fun x : I => f x)
      (LISPowerLaw.Proofs.ExcursionRegularity.affineIntervalParam a c u) := by
  have hleft : (ratInterval j).1 < (u : ℝ) := huniq.1
  have hright : (u : ℝ) < (ratInterval j).2 := huniq.2.1
  let r : ℝ := min ((u : ℝ) - (ratInterval j).1) ((ratInterval j).2 - u) / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hchildLocal : IsLocalMin (LISPowerLaw.subExcursion f a c hac h) u := by
    change ∀ᶠ v : I in 𝓝 u,
      (LISPowerLaw.subExcursion f a c hac h) u ≤
        (LISPowerLaw.subExcursion f a c hac h) v
    filter_upwards [Metric.ball_mem_nhds u hr] with v hv
    have hvSub : dist v u < r := by simpa only [Metric.mem_ball] using hv
    have hvReal : dist (v : ℝ) (u : ℝ) < r := by
      simpa only [show dist v u = dist (v : ℝ) (u : ℝ) from rfl] using hvSub
    have hvAbs : |(v : ℝ) - (u : ℝ)| < r := by
      simpa only [Real.dist_eq] using hvReal
    have hru : r ≤ ((u : ℝ) - (ratInterval j).1) / 2 := by
      dsimp [r]
      have := min_le_left ((u : ℝ) - (ratInterval j).1)
        ((ratInterval j).2 - (u : ℝ))
      nlinarith
    have hrv : r ≤ ((ratInterval j).2 - (u : ℝ)) / 2 := by
      dsimp [r]
      have := min_le_right ((u : ℝ) - (ratInterval j).1)
        ((ratInterval j).2 - (u : ℝ))
      nlinarith
    have hvleft : (ratInterval j).1 < (v : ℝ) := by
      rw [abs_lt] at hvAbs
      linarith
    have hvright : (v : ℝ) < (ratInterval j).2 := by
      rw [abs_lt] at hvAbs
      linarith
    by_cases heq : v = u
    · simp [heq]
    · exact le_of_lt (huniq.2.2 v (le_of_lt hvleft) (le_of_lt hvright) heq)
  exact isLocalMin_parent_of_isLocalMin_subExcursion hac h u hu hchildLocal

/-- A unique interior child minimum gives a parent local minimum at the affine image; parent
strictness then supplies a rational interval on which it is the unique minimum. -/
theorem exists_uniqueRatInterval_parent_of_childUnique
    {f : C(I, ℝ)} {a c : I} (hac : a < c) (h : ℝ)
    (hprops : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima f)
    {j : ℕ} {u : I} (hu : u ∈ Set.Ioo (0 : I) 1)
    (hchild : IsUniqueMinOn (LISPowerLaw.subExcursion f a c hac h)
      (ratInterval j).1 (ratInterval j).2 u) :
    ∃ i, IsUniqueMinOn f (ratInterval i).1 (ratInterval i).2
      (LISPowerLaw.Proofs.ExcursionRegularity.affineIntervalParam a c u) := by
  let m := LISPowerLaw.Proofs.ExcursionRegularity.affineIntervalParam a c u
  have hparentLocal := isLocalMin_parent_of_isUniqueMinOn_subExcursion hac h hu hchild
  have hu0 : 0 < (u : ℝ) := by exact_mod_cast hu.1
  have hu1 : (u : ℝ) < 1 := by exact_mod_cast hu.2
  have ha0 := a.2.1
  have hc1 := c.2.2
  have hacR : (a : ℝ) < c := by exact_mod_cast hac
  have hm0 : 0 < (m : ℝ) := by
    change 0 < (1 - (u : ℝ)) * a + u * c
    nlinarith [mul_pos hu0 (lt_of_le_of_lt a.2.1 hacR)]
  have hm1 : (m : ℝ) < 1 := by
    change (1 - (u : ℝ)) * a + u * c < 1
    have haLt1 : (a : ℝ) < 1 := lt_of_lt_of_le hacR c.2.2
    nlinarith [mul_pos (sub_pos.mpr hu1) (sub_pos.mpr haLt1)]
  have hparentLocal' : IsLocalMin (fun x : I => f x) m := by
    simpa only [m] using hparentLocal
  obtain ⟨ε, hε, hstrict⟩ := hprops.1 m hm0 hm1 hparentLocal'
  exact exists_ratInterval_uniqueMin_of_strictInteriorPoint hm0 hm1
    ⟨ε, hε, hstrict⟩

/-- A child unique minimum whose parent point is a local minimum has a corresponding
`cellSignRelation` witness for any parent sign sequence. -/
theorem exists_cellSignRelation_of_childUnique_parentLocalMin
    {f : C(I, ℝ)} {s : ℕ → Sign} {a c : I} (hac : a < c) (h : ℝ)
    {j : ℕ} {u : I} (hu : u ∈ Set.Ioo (0 : I) 1)
    (hchild : IsUniqueMinOn (LISPowerLaw.subExcursion f a c hac h)
      (ratInterval j).1 (ratInterval j).2 u)
    (hparent : IsLocalMin (fun t : I => f t)
      (LISPowerLaw.Proofs.ExcursionRegularity.affineIntervalParam a c u))
    (hprops : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima f) :
    ∃ sg : Sign, cellSignRelation f s a c hac h j sg := by
  let m := LISPowerLaw.Proofs.ExcursionRegularity.affineIntervalParam a c u
  have hu0 : 0 < (u : ℝ) := by exact_mod_cast hu.1
  have hu1 : (u : ℝ) < 1 := by exact_mod_cast hu.2
  have ha0 := a.2.1
  have ha1 := a.2.2
  have hc0 := c.2.1
  have hc1 := c.2.2
  have hacR : (a : ℝ) < c := by exact_mod_cast hac
  have hm0 : 0 < (m : ℝ) := by
    change 0 < (1 - (u : ℝ)) * a + u * c
    nlinarith [mul_pos hu0 (lt_of_le_of_lt ha0 hacR)]
  have hm1 : (m : ℝ) < 1 := by
    change (1 - (u : ℝ)) * a + u * c < 1
    have haLt1 : (a : ℝ) < 1 := lt_of_lt_of_le hacR hc1
    nlinarith [mul_pos (sub_pos.mpr hu1) (sub_pos.mpr haLt1)]
  obtain ⟨ε, hε, hstrict⟩ := hprops.1 m hm0 hm1 hparent
  have hparentUnique := exists_ratInterval_uniqueMin_of_strictInteriorPoint
    (f := fun t : I => f t) hm0 hm1 ⟨ε, hε, hstrict⟩
  obtain ⟨sg, hsign⟩ := exists_minSign_of_unique_interval hparentUnique
  refine ⟨sg, ?_⟩
  exact ⟨u, m, hu, hchild, rfl, hsign⟩

/-- Every interior child minimum has a parent sign witness on a regular parent path. -/
theorem exists_cellSignRelation_of_childUnique
    {f : C(I, ℝ)} {s : ℕ → Sign} {a c : I} (hac : a < c) (h : ℝ)
    {j : ℕ} {u : I} (hu : u ∈ Set.Ioo (0 : I) 1)
    (hchild : IsUniqueMinOn (LISPowerLaw.subExcursion f a c hac h)
      (ratInterval j).1 (ratInterval j).2 u)
    (hprops : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima f) :
    ∃ sg : Sign, cellSignRelation f s a c hac h j sg := by
  exact exists_cellSignRelation_of_childUnique_parentLocalMin hac h hu hchild
    (isLocalMin_parent_of_isUniqueMinOn_subExcursion hac h hu hchild) hprops
/-- Distinct coordinates in the canonical enumeration select distinct minimum points. -/
theorem canonicalChildMinimum_injective {Ω : Type*} [MeasurableSpace Ω]
    (f : Ω → C(I, ℝ)) (hinf : ∀ ω,
      {j : ℕ | canonicalChildMinimumIndex (f ω) j}.Infinite) :
    ∀ ω, Function.Injective (fun n =>
      ratIntervalMinimumSelector (Nat.nth (canonicalChildMinimumIndex (f ω)) n) (f ω)) := by
  intro ω n k hEq
  have hInf := hinf ω
  have hn := Nat.nth_mem_of_infinite hInf n
  have hk := Nat.nth_mem_of_infinite hInf k
  have hnk : Nat.nth (canonicalChildMinimumIndex (f ω)) n =
      Nat.nth (canonicalChildMinimumIndex (f ω)) k := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hnot := hk.2.2 (Nat.nth _ n) hlt
      exact hnot (by simpa [hEq] using hn.2.1)
    · have hnot := hn.2.2 (Nat.nth _ k) hgt
      exact hnot (by simpa [hEq.symm] using hk.2.1)
  exact Nat.nth_injective hInf hnk
end LISPowerLaw.Proofs.Branching

end
