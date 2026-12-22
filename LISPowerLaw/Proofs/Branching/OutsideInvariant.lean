module

public import LISPowerLaw.Proofs.Branching.Observations

/-! What is unchanged when one live cell and its interior marks are resampled. -/

@[expose] public section

namespace LISPowerLaw.Proofs.Branching

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal
open TagBranching Classical

noncomputable section

variable {k : ℕ} {h : ℝ} {f g : C(I, ℝ)} {t v : I} {s r : Marks}

theorem live.self (ht : live f t h) : t ∈ cellOf f t h := mem_cellOf_self ht.1 ht.2

theorem live.width (ht : live f t h) : (ends f t h).1 < (ends f t h).2 :=
  cellLo_lt_cellHi_of_superlevel ht.1 ht.2

theorem live.interval (ht : live f t h) :
    cellOf f t h = Set.Ioo (ends f t h).1 (ends f t h).2 :=
  cellOf_eq_Ioo_cellEndpoints ht.1 ht.2

theorem live.state_eq (ht : live f t h) (s : Marks) :
    state f s t h = signed f s _ _ ht.width h := dite_eq_left ht.width

theorem state_eq_of_cell (he : cellOf f t h = cellOf f v h) (s : Marks) :
    state f s t h = state f s v h := by
  have hend : ends f t h = ends f v h := by simp only [ends, he]
  unfold state
  rw [hend]

def external (f : C(I, ℝ)) (t : I) (h : ℝ) : Set ℕ :=
  {j | ∃ m, m ∈ Set.Ioo (0 : I) 1 ∧ m ∉ cellOf f t h ∧ IsUniqueMinOn f (ratInterval j).1 (ratInterval j).2 m}

/-- Both paths have the same live cell and agree off it. -/
structure SameOutside (f g : C(I, ℝ)) (t v : I) (h : ℝ) : Prop where
  left : live f t h
  right : live g v h
  cell : cellOf f t h = cellOf g v h
  off : Set.EqOn f g (cellOf f t h)ᶜ

namespace SameOutside

theorem symm (d : SameOutside f g t v h) : SameOutside g f v t h :=
  ⟨d.right,d.left,d.cell.symm,by rw [← d.cell]; exact d.off.symm⟩

theorem levels (d : SameOutside f g t v h) {q : ℝ} (hq : q ≤ h) (x : I) :
    q < f x ↔ q < g x := by
  by_cases hx : x ∈ cellOf f t h
  · exact iff_of_true (hq.trans_lt (cellOf_subset_superlevel _ _ _ hx).2)
      (hq.trans_lt (cellOf_subset_superlevel _ _ _ (d.cell ▸ hx : x ∈ cellOf g v h)).2)
  · rw [d.off hx]

theorem cells (d : SameOutside f g t v h) {q : ℝ} (hq : q ≤ h) (x : I) :
    cellOf f x q = cellOf g x q := by
  unfold cellOf
  congr 1
  ext y
  simp only [Set.mem_ofPred_eq, d.levels hq]

theorem unique (d : SameOutside f g t v h) {m : I} (hm : m ∈ Set.Ioo (0 : I) 1)
    (ho : m ∉ cellOf f t h) {a b : ℝ} (hu : IsUniqueMinOn f a b m) :
    IsUniqueMinOn g a b m := by
  refine ⟨hu.1,hu.2.1,?_⟩
  intro x hax hxb hne
  rw [← d.off ho]
  by_cases hx : x ∈ cellOf f t h
  · have hxg : h < g x := (d.levels le_rfl x).mp (cellOf_subset_superlevel _ _ _ hx).2
    refine lt_of_le_of_lt (le_of_not_gt fun hhigh => ho ?_) hxg
    rw [show cellOf f t h = cellOf f x h from connectedComponentIn_eq hx]
    apply (mem_cellOf_iff_uIcc_subset _ _ _ _).mpr
    intro y hy
    have hyi := Set.ordConnected_Ioo.uIcc_subset (cellOf_subset_superlevel _ _ _ hx).1 hm hy
    refine ⟨hyi, hhigh.trans_le ?_⟩
    by_cases hym : y = m
    · exact hym ▸ le_rfl
    have hyr : (y : ℝ) ∈ Set.uIcc (x : ℝ) (m : ℝ) := by
      rcases Set.mem_uIcc.mp hy with h' | h'
      · exact Set.mem_uIcc.mpr (.inl ⟨h'.1,h'.2⟩)
      · exact Set.mem_uIcc.mpr (.inr ⟨h'.1,h'.2⟩)
    have hyab := Set.uIcc_subset_Icc (show (x : ℝ) ∈ Set.Icc a b from ⟨hax,hxb⟩)
      ⟨hu.1.le,hu.2.1.le⟩ hyr
    exact (hu.2.2 y hyab.1 hyab.2 hym).le
  · rw [← d.off hx]
    exact hu.2.2 _ hax hxb hne

theorem marks (d : SameOutside f g t v h) (hs : Set.EqOn s r (external f t h))
    {m : I} (hm : m ∈ Set.Ioo (0 : I) 1) (ho : m ∉ cellOf f t h) {sg : Sign}
    (hmk : MinSign f s m sg) : MinSign g r m sg := by
  rcases hmk with ⟨j,hj,hmin,hsj⟩
  refine ⟨j,d.unique hm ho hj,fun i hi hi' =>
    hmin i hi (d.symm.unique hm (by rwa [← d.cell]) hi'),?_⟩
  exact (hs (show j ∈ external f t h from ⟨m,hm,ho,hj⟩)).symm.trans hsj

theorem lows (d : SameOutside f g t v h) (hs : Set.EqOn s r (external f t h))
    {j : ℕ} {sg : Sign} (hl : low f s h j sg) : low g r h j sg := by
  obtain ⟨m,hm,hu,hb,hsg⟩ := hl
  have ho : m ∉ cellOf f t h := fun hx => hb.not_gt (cellOf_subset_superlevel _ _ _ hx).2
  exact ⟨m,hm,d.unique hm ho hu,(d.off ho) ▸ hb,d.marks hs hm ho hsg⟩

theorem sameLow (d : SameOutside f g t v h) (hs : Set.EqOn s r (external f t h)) :
    low f s h = low g r h := by
  funext j sg
  apply propext
  refine ⟨d.lows hs,?_⟩
  rintro ⟨m,hm,hu,hb,hsg⟩
  have ho : m ∉ cellOf g v h := fun hx => hb.not_gt (cellOf_subset_superlevel _ _ _ hx).2
  have ho' : m ∉ cellOf f t h := by rwa [d.cell]
  refine ⟨m,hm,d.symm.unique hm ho hu,by rw [d.off ho']; exact hb,?_⟩
  obtain ⟨i,hi,hle,hsi⟩ := hsg
  have hi' := d.symm.unique hm ho hi
  exact ⟨i,hi',fun n hn hn' => hle n hn (d.unique hm ho' hn'),
    (hs (show i ∈ external f t h from ⟨m,hm,ho',hi'⟩)).trans hsi⟩

theorem other (d : SameOutside f g t v h) (hs : Set.EqOn s r (external f t h))
    {x : I} (hx : live f x h) (hxt : x ∉ cellOf f t h) :
    state f s x h = state g r x h := by
  have hg : live g x h := ⟨hx.1,(d.levels le_rfl _).mp hx.2⟩
  have he : ends f x h = ends g x h := by simp only [ends, d.cells le_rfl]
  have hdis : cellOf f x h ⊆ (cellOf f t h)ᶜ := by
    intro y hy hy'
    have heq : cellOf f x h = cellOf f t h :=
      (show cellOf f x h = cellOf f y h from connectedComponentIn_eq hy).trans
        (connectedComponentIn_eq hy').symm
    exact hxt (heq ▸ hx.self)
  rw [hx.interval] at hdis
  have hc := closure_minimal hdis (isOpen_cellOf f t h).isClosed_compl
  rw [closure_Ioo hx.width.ne] at hc
  rw [hx.state_eq, hg.state_eq]
  generalize_proofs hab hgb
  revert hgb
  rw [← he]
  intro hgb
  let a := (ends f x h).1
  let b := (ends f x h).2
  have hpar (u : I) : ExcursionRegularity.affineIntervalParam a b u ∉ cellOf f t h := by
    apply hc
    exact ExcursionRegularity.affineIntervalParam_bounds a b u (show (a : ℝ) ≤ b from hx.width.le)
  have hsub : subExcursion f a b hx.width h = subExcursion g a b hx.width h := by
    funext u
    exact congrArg (fun z => (z - h) / Real.sqrt ((b : ℝ) - a)) (d.off (hpar u))
  refine Prod.ext hsub ?_
  funext j sg
  apply propext
  have aux {u m : I} (hu : u ∈ Set.Ioo (0 : I) 1)
      (heq : (m : ℝ) = (1 - (u : ℝ)) * a + u * b) :
      m ∈ Set.Ioo (0 : I) 1 ∧ m ∉ cellOf f t h := by
    have hm : m = ExcursionRegularity.affineIntervalParam a b u := Subtype.ext heq
    refine ⟨?_,hm ▸ hpar u⟩
    have hab' : (a : ℝ) < b := hx.width
    have hu0 : 0 < (u : ℝ) := hu.1
    have hu1 : (u : ℝ) < 1 := hu.2
    change 0 < (m : ℝ) ∧ (m : ℝ) < 1
    rw [heq]
    constructor
    · nlinarith [a.property.1,mul_pos hu0 (sub_pos.mpr hab')]
    · nlinarith [b.property.2,mul_pos (sub_pos.mpr hu1) (sub_pos.mpr hab')]
  change cellSignRelation f s a b hx.width h j sg ↔ cellSignRelation g r a b hx.width h j sg
  unfold cellSignRelation
  rw [hsub]
  constructor
  · rintro ⟨u,m,hu,hmin,heq,hsg⟩
    have hm := aux hu heq
    exact ⟨u,m,hu,hmin,heq,d.marks hs hm.1 hm.2 hsg⟩
  · rintro ⟨u,m,hu,hmin,heq,i,hi,hle,hsi⟩
    have hm := aux hu heq
    have hi' := d.symm.unique hm.1 (by rw [← d.cell]; exact hm.2) hi
    exact ⟨u,m,hu,hmin,heq,i,hi',fun n hn hn' => hle n hn (d.unique hm.1 hm.2 hn'),
      (hs (show i ∈ external f t h from ⟨m,hm.1,hm.2,hi'⟩)).trans hsi⟩

end SameOutside

structure Move (i : Fin k) (h : ℝ) (x y : Sample k) : Prop where
  paths : SameOutside x.1.1 y.1.1 (x.1.2 i) (y.1.2 i) h
  signs : Set.EqOn x.2 y.2 (external x.1.1 (x.1.2 i) h)
  tags : ∀ j, j ≠ i → x.1.2 j = y.1.2 j

variable {i : Fin k} {x y : Sample k} {J : Finset (Fin k)}
  {π : Fin k → Fin k} {B : Set (Past k)}

theorem Move.symm (d : Move i h x y) : Move i h y x := by
  refine ⟨d.paths.symm,?_,fun j hj => (d.tags j hj).symm⟩
  rintro j ⟨m,hm,ho,hu⟩
  exact (d.signs (show j ∈ external x.1.1 (x.1.2 i) h from
    ⟨m,hm,by rwa [d.paths.cell],d.paths.symm.unique hm ho hu⟩)).symm

theorem Move.cell (d : Move i h x y) (j : Fin k) {q : ℝ} (hq : q ≤ h) :
    cellOf x.1.1 (x.1.2 j) q = cellOf y.1.1 (y.1.2 j) q := by
  rw [d.paths.cells hq]
  by_cases e : j = i
  · subst j
    have hmem : x.1.2 i ∈ cellOf y.1.1 (y.1.2 i) q :=
      cellOf_mono_level _ _ hq (d.paths.cell ▸ d.paths.left.self)
    exact (connectedComponentIn_eq hmem).symm
  · rw [d.tags j e]

theorem Move.past_eq (d : Move i h x y) : past h x = past h y := by
  refine Prod.ext (funext fun u => ?_) (Prod.ext (d.paths.sameLow d.signs) ?_)
  · change min (x.1.1 u) h = min (y.1.1 u) h
    by_cases hu : u ∈ cellOf x.1.1 (x.1.2 i) h
    · have hl := (cellOf_subset_superlevel _ _ _ hu).2
      rw [min_eq_right hl.le, min_eq_right ((d.paths.levels le_rfl u).mp hl).le]
    · rw [d.paths.off hu]
  · funext j q
    simp only [past, ends, d.cell j (min_le_right _ h)]

theorem Move.stratum_mem (d : Move i h x y) (hx : x ∈ stratum h J π B) :
    y ∈ stratum h J π B := by
  have hy (j : J) : live y.1.1 (y.1.2 j) h := by
    by_cases e : j.val = i
    · rw [e]; exact d.paths.right
    · rw [← d.tags j e]
      exact ⟨(hx.2.1 j).1, (d.paths.levels le_rfl _).mp (hx.2.1 j).2⟩
  refine ⟨d.past_eq ▸ hx.1,hy,fun j l => ?_⟩
  have hiff {f : C(I, ℝ)} {t v : I} (hv : live f v h) :
      v ∈ cellOf f t h ↔ cellOf f t h = cellOf f v h :=
    ⟨fun hv' => connectedComponentIn_eq hv',fun he => he.symm ▸ hv.self⟩
  rw [← hx.2.2 j l,hiff (hy l),hiff (hx.2.1 l),d.cell j le_rfl,d.cell l le_rfl]

theorem Move.other_state (d : Move i h x y) (hx : x ∈ stratum h J π B)
    (hi : i ∈ J) (j : J) (hj : π j ≠ π i) :
    state x.1.1 x.2 (x.1.2 j) h = state y.1.1 y.2 (y.1.2 j) h := by
  rw [← d.tags j (fun e => hj (congrArg π e))]
  exact d.paths.other d.signs (hx.2.1 j)
    (fun hm => hj ((hx.2.2 ⟨i,hi⟩ j).mp hm).symm)

theorem move_tag {u : Fin k → I} (ht : live f t h) (hv : v ∈ cellOf f t h) :
    Move i h ((f, Function.update u i t),s) ((f, Function.update u i v),s) := by
  refine ⟨?_, Set.eqOn_refl _ _, ?_⟩
  · simp only [Function.update_self]
    exact ⟨ht,cellOf_subset_superlevel _ _ _ hv,connectedComponentIn_eq hv,Set.eqOn_refl _ _⟩
  · intro j hj
    simp [hj]

end

end LISPowerLaw.Proofs.Branching

end
