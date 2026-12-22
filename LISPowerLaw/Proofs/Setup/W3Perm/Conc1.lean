module

public import LISPowerLaw.Proofs.Setup.W3Perm.Defs

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped unitInterval

namespace LISPowerLaw.Setup.W3Perm

open LISPowerLaw

/-- `m` is the strict interior minimiser of `f` on `[x,y]` -/
def IsMinPt (f : I → ℝ) (x y m : I) : Prop :=
  x < m ∧ m < y ∧ ∀ u : I, x ≤ u → u ≤ y → u ≠ m → f m < f u

theorem IsMinPt.unique {f : I → ℝ} {x y m m' : I} (h : IsMinPt f x y m) (h' : IsMinPt f x y m') :
    m = m' := by
  by_contra hne
  have h1 := h.2.2 m' h'.1.le h'.2.1.le (Ne.symm hne)
  have h2 := h'.2.2 m h.1.le h.2.1.le hne
  exact lt_asymm h1 h2

theorem exists_minSign (f : I → ℝ) (s : ℕ → Sign) {x y m : I} (h : IsMinPt f x y m) :
    ∃ sg, MinSign f s m sg := by
  classical
  have hxm : (x : ℝ) < m := Subtype.coe_lt_coe.mpr h.1
  have hmy : (m : ℝ) < y := Subtype.coe_lt_coe.mpr h.2.1
  obtain ⟨a, hxa, ham⟩ := exists_rat_btwn hxm
  obtain ⟨b, hmb, hby⟩ := exists_rat_btwn hmy
  obtain ⟨j, hr⟩ : ∃ j, ratInterval j = (a, b) :=
    ⟨(Denumerable.eqv (ℚ × ℚ)) (a, b), by
      unfold ratInterval
      exact Denumerable.ofNat_encode (α := ℚ × ℚ) (a, b)⟩
  have hex : ∃ j, IsUniqueMinOn f (ratInterval j).1 (ratInterval j).2 m := by
    refine ⟨j, ?_⟩
    rw [hr]
    refine ⟨ham, hmb, fun u hau hub hne => h.2.2 u ?_ ?_ hne⟩
    · exact Subtype.coe_le_coe.mp (hxa.le.trans hau)
    · exact Subtype.coe_le_coe.mp (hub.trans hby.le)
  refine ⟨s (Nat.find hex), Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi, rfl⟩

theorem MinSign.unique {f : I → ℝ} {s : ℕ → Sign} {m : I} {sg sg' : Sign}
    (h : MinSign f s m sg) (h' : MinSign f s m sg') : sg = sg' := by
  obtain ⟨j, hj, hjmin, rfl⟩ := h
  obtain ⟨j', hj', hjmin', rfl⟩ := h'
  have : j = j' := by
    rcases lt_trichotomy j j' with hlt | heq | hgt
    · exact absurd hj (hjmin' j hlt)
    · exact heq
    · exact absurd hj' (hjmin j' hgt)
  rw [this]

theorem minSign_plus_iff_not_minus {f : I → ℝ} {s : ℕ → Sign} {x y m : I}
    (h : IsMinPt f x y m) : MinSign f s m Sign.plus ↔ ¬ MinSign f s m Sign.minus := by
  obtain ⟨sg, hsg⟩ := exists_minSign f s h
  constructor
  · intro hp hm
    exact absurd (MinSign.unique hp hm) (by decide)
  · intro hn
    cases sg with
    | plus => exact hsg
    | minus => exact absurd hsg hn

theorem minBetween_iff {f : I → ℝ} {s : ℕ → Sign} {x y m : I} (h : IsMinPt f x y m)
    (sg : Sign) : MinBetween f s x y sg ↔ MinSign f s m sg := by
  constructor
  · rintro ⟨_, m', hxm, hmy, hstrict, hms⟩
    have : m' = m := IsMinPt.unique ⟨hxm, hmy, hstrict⟩ h
    rw [this] at hms; exact hms
  · intro hms
    exact ⟨h.1.trans h.2.1, m, h.1, h.2.1, h.2.2, hms⟩

theorem excPrec_of_lt {f : I → ℝ} {s : ℕ → Sign} {x y : I} (hxy : x < y) :
    ExcPrec f s x y ↔ MinBetween f s x y Sign.plus := by
  unfold ExcPrec
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h.1 (not_lt.2 hxy.le)
  · exact Or.inl

theorem excPrec_of_gt {f : I → ℝ} {s : ℕ → Sign} {x y : I} (hxy : x < y) :
    ExcPrec f s y x ↔ MinBetween f s x y Sign.minus := by
  unfold ExcPrec
  constructor
  · rintro (h | h)
    · exact absurd h.1 (not_lt.2 hxy.le)
    · exact h
  · exact Or.inr

/-- the min point of a triple: for a sorted regular triple, the min of `[a,c]` is that of `[a,b]` or `[b,c]`. -/
theorem minPt_triple {f : I → ℝ} {a b c p q r : I} (hab : a < b) (hbc : b < c)
    (hp : IsMinPt f a b p) (hq : IsMinPt f b c q) (hr : IsMinPt f a c r) : r = p ∨ r = q := by
  rcases lt_trichotomy r b with h | h | h
  · left
    exact (hp.unique (⟨hr.1, h, fun u hau hub hne => hr.2.2 u hau (hub.trans hbc.le) hne⟩ :
      IsMinPt f a b r)).symm
  · exfalso
    subst h
    have h1 := hr.2.2 p hp.1.le (hp.2.1.le.trans hbc.le) (ne_of_lt hp.2.1)
    have h2 := hp.2.2 r hab.le le_rfl (ne_of_gt hp.2.1)
    exact lt_asymm h1 h2
  · right
    exact (hq.unique (⟨h, hr.2.1, fun u hbu huc hne => hr.2.2 u (hab.le.trans hbu) huc hne⟩ :
      IsMinPt f b c r)).symm

def Reg' (f : I → ℝ) (x y : I) : Prop := ∃ m, IsMinPt f x y m

/-- the "good pair" predicate: a regular pair, in either order -/
def Wf (f : I → ℝ) (x y : I) : Prop := (x < y ∧ Reg' f x y) ∨ (y < x ∧ Reg' f y x)

theorem Wf.symm {f : I → ℝ} {x y : I} (h : Wf f x y) : Wf f y x := Or.symm h

theorem Wf.reg_of_lt {f : I → ℝ} {x y : I} (h : Wf f x y) (hxy : x < y) : Reg' f x y := by
  rcases h with h | h
  · exact h.2
  · exact absurd h.1 (not_lt.2 hxy.le)

theorem nocycle1 {f : I → ℝ} {s : ℕ → Sign} {a b c : I} (hab : a < b) (hbc : b < c)
    (h1 : Reg' f a b) (h2 : Reg' f b c) (h3 : Reg' f a c) :
    ¬ (ExcPrec f s a b ∧ ExcPrec f s b c ∧ ExcPrec f s c a) := by
  obtain ⟨p, hp⟩ := h1
  obtain ⟨q, hq⟩ := h2
  obtain ⟨r, hr⟩ := h3
  rintro ⟨e1, e2, e3⟩
  rw [excPrec_of_lt hab, minBetween_iff hp] at e1
  rw [excPrec_of_lt hbc, minBetween_iff hq] at e2
  rw [excPrec_of_gt (hab.trans hbc), minBetween_iff hr] at e3
  rcases minPt_triple hab hbc hp hq hr with h | h
  · subst h; exact absurd (MinSign.unique e1 e3) (by decide)
  · subst h; exact absurd (MinSign.unique e2 e3) (by decide)

theorem nocycle2 {f : I → ℝ} {s : ℕ → Sign} {a b c : I} (hab : a < b) (hbc : b < c)
    (h1 : Reg' f a b) (h2 : Reg' f b c) (h3 : Reg' f a c) :
    ¬ (ExcPrec f s a c ∧ ExcPrec f s c b ∧ ExcPrec f s b a) := by
  obtain ⟨p, hp⟩ := h1
  obtain ⟨q, hq⟩ := h2
  obtain ⟨r, hr⟩ := h3
  rintro ⟨e1, e2, e3⟩
  rw [excPrec_of_lt (hab.trans hbc), minBetween_iff hr] at e1
  rw [excPrec_of_gt hbc, minBetween_iff hq] at e2
  rw [excPrec_of_gt hab, minBetween_iff hp] at e3
  rcases minPt_triple hab hbc hp hq hr with h | h
  · subst h; exact absurd (MinSign.unique e1 e3) (by decide)
  · subst h; exact absurd (MinSign.unique e1 e2) (by decide)

theorem Wf.anti {f : I → ℝ} {s : ℕ → Sign} {x y : I} (h : Wf f x y) :
    (ExcPrec f s x y ↔ ¬ ExcPrec f s y x) := by
  rcases lt_or_gt_of_ne (show x ≠ y by
    rintro rfl
    rcases h with h | h <;> exact lt_irrefl _ h.1) with hxy | hxy
  · obtain ⟨m, hm⟩ := h.reg_of_lt hxy
    rw [excPrec_of_lt hxy, excPrec_of_gt hxy, minBetween_iff hm, minBetween_iff hm]
    exact minSign_plus_iff_not_minus hm
  · obtain ⟨m, hm⟩ := h.symm.reg_of_lt hxy
    rw [excPrec_of_gt hxy, excPrec_of_lt hxy, minBetween_iff hm, minBetween_iff hm]
    constructor
    · intro h1 h2; exact (minSign_plus_iff_not_minus hm).1 h2 h1
    · intro h1; by_contra h2; exact h1 ((minSign_plus_iff_not_minus hm).2 h2)

theorem Wf.trans_aux {f : I → ℝ} {s : ℕ → Sign} {x y z : I} (hxy : Wf f x y) (hyz : Wf f y z)
    (hxz : Wf f x z) (e1 : ExcPrec f s x y) (e2 : ExcPrec f s y z) : ExcPrec f s x z := by
  by_contra hn
  have e3 : ExcPrec f s z x := by
    by_contra h3
    exact hn ((hxz.anti (s := s)).2 h3)
  have hne : x ≠ y ∧ y ≠ z ∧ x ≠ z := by
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl; rcases hxy with h | h <;> exact lt_irrefl _ h.1
    · rintro rfl; rcases hyz with h | h <;> exact lt_irrefl _ h.1
    · rintro rfl; rcases hxz with h | h <;> exact lt_irrefl _ h.1
  have R := fun {u v : I} (hh : Wf f u v) (huv : u < v) => hh.reg_of_lt huv
  rcases lt_or_gt_of_ne hne.1 with h1 | h1 <;> rcases lt_or_gt_of_ne hne.2.1 with h2 | h2 <;>
    rcases lt_or_gt_of_ne hne.2.2 with h3 | h3
  · -- x<y, y<z, x<z : a=x b=y c=z, cycle a◁b◁c◁a
    exact nocycle1 h1 h2 (R hxy h1) (R hyz h2) (R hxz h3) ⟨e1, e2, e3⟩
  · exact absurd (h1.trans h2) (not_lt.2 h3.le)
  · -- x<y, z<y, x<z : a=x b=z c=y
    exact nocycle2 h3 h2 (R hxz h3) (R hyz.symm h2) (R hxy h1) ⟨e1, e2, e3⟩
  · -- x<y, z<y, z<x : a=z b=x c=y
    exact nocycle1 h3 h1 (R hxz.symm h3) (R hxy h1) (R hyz.symm h2) ⟨e3, e1, e2⟩
  · -- y<x, y<z, x<z : a=y b=x c=z
    exact nocycle2 h1 h3 (R hxy.symm h1) (R hxz h3) (R hyz h2) ⟨e2, e3, e1⟩
  · -- y<x, y<z, z<x : a=y b=z c=x
    exact nocycle1 h2 h3 (R hyz h2) (R hxz.symm h3) (R hxy.symm h1) ⟨e2, e3, e1⟩
  · exact absurd (h2.trans h1) (not_lt.2 h3.le)
  · -- y<x, z<y, z<x : a=z b=y c=x
    exact nocycle2 h2 h1 (R hyz.symm h2) (R hxy.symm h1) (R hxz.symm h3) ⟨e3, e1, e2⟩
