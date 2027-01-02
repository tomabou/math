import NR15.Flag.Consent

/-! Width progress is obtained from the actual terminal tree, including
the case of a strict cap and the case of a newly tight candidate. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Consent
open NR53 NR53.Branched NR53.Forest NR53.Phase
open Finset Locations
variable {F : Type} [Field F] [DecidableEq F] {t : Digit.Stage F} {s : Digit.Frame F}
  {G : Locations t.rows (tree t s).1 (count (tree t s)+1)} {f : Fin (count (tree t s)+1) → ℕ}
  {M : ℕ}

theorem vertices (t : Digit.Stage F) (s : Digit.Frame F) :
    (t.read s).vertices = (t.read s).dual.live.card + 1 :=
  congrArg Nat.succ (live_count t.rows (tree t s)).symm

variable (a : Sites t s G f)
include a
local notation "A" => t.array.matrix
local notation "B" => Snapshot.chosen (t.read s)
local notation "S" => Snapshot.live (t.read s)
local notation "D" => Snapshot.dual (t.read s)
local notation "W" => markedCost t.charge (Snapshot.marks (t.read s))
local notation "Y" => plan t s M
local notation "V" => t.read (Motion.result (plan t s M))
local notation "d" => Motion.horizon (plan t s M)
local notation "X" => job t s

theorem Sites.prepared : Snapshot.Prepared A t.charge V := by
  have j := a.working.ready
  have l := (a.choices.apply (u:=fun i => min d (f i)) a.forest.fits j.valid
    (fun _ _ => min_le_right _ _)).1
  refine ⟨(a.fit (M:=M)).valid,?_,?_,(vertices ..).ge⟩
  · rw [a.effect]
    exact preserve a.forest.paths j.coherent l
  · rw [a.effect]
    exact j.nested.moved _ _

theorem Sites.limit (ord : scarce t s = false) :
    ∃ k ∈ G.pick S, (∀ j ∈ G.pick S, f k ≤ f j) ∧ d = min M (f k) := by
  obtain ⟨_,k,⟨v,w⟩,e⟩ := bounded a.forest masks a.depot a.valid a.limits
  have u := mt a.special.mpr (Bool.eq_false_iff.mp ord)
  rw [ite_eq_right u] at w
  exact ⟨k,v,w,congrArg (min M) e⟩

theorem Sites.ordinary (ord : scarce t s = false) :
    (V).dual = G.move D (G.width S (fun _ => d)) ∧
      ∀ j ∈ G.pick S, d ≤ f j := by
  obtain ⟨k,_,v,w⟩ := a.limit (M:=M) ord
  have j (i) (hi : i ∈ G.pick S) : d ≤ f i := w.le.trans ((min_le_right _ _).trans (v i hi))
  refine ⟨?_,j⟩
  rw [a.effect]
  congr 1
  funext i
  unfold Locations.width
  split
  · exact min_eq_left (j i (by assumption))
  rfl


theorem Sites.shift (ord : scarce t s = false) :
    Tail.Shift A t.charge (t.read s) V d (G.profit S (fun _ => d)) := by
  obtain ⟨m,q⟩ := a.ordinary (M:=M) ord
  obtain ⟨l,w⟩ := a.choices.apply (u:=fun _ => d) a.forest.fits a.working.ready.valid q
  refine ⟨a.prepared.valid,rfl,rfl,rfl,?_,?_,?_,
    common_gain a.forest.reduced (mt a.special.mpr (Bool.eq_false_iff.mp ord)) _⟩
  · rw [vertices,vertices,m]
    exact Nat.succ_le_succ (card_le_card (moved_live ..))
  · intro i hi
    have y := (a.fit (M:=M)).charge i hi
    change (D).price i - (Motion.extra Y i.val:ℤ) = (V).dual.price i - d at y
    omega
  · rw [m]
    exact gains a.forest.reduced l

theorem Sites.stop (ord : scarce t s = false) :
    d = M ∨ (V).vertices < (t.read s).vertices ∨
      ∃ J K, Tight A W (V).dual B S J K ∧ (S \ K).card = 2 := by
  by_cases e : d = M
  · exact Or.inl e
  obtain ⟨k,hk,_,j⟩ := a.limit (M:=M) ord
  obtain ⟨m,q⟩ := a.ordinary (M:=M) ord
  have l := (a.choices.apply (u:=fun _ => d) a.forest.fits a.working.ready.valid q).1
  have g : d = f k := j.trans (min_eq_right (le_of_not_ge fun l => e (j.trans (min_eq_left l))))
  have w := a.choices.hit l hk g
  dsimp only at w
  rw [← m] at w
  right
  rcases w with ⟨i,hi,z⟩ | ⟨J,K,o,h⟩
  · left
    rw [vertices,vertices]
    apply Nat.succ_lt_succ
    apply card_lt_card
    refine ⟨m.symm ▸ moved_live G D (G.width S (fun _ => d)),fun b => ?_⟩
    exact (Prices.mem_live.mp (b (Prices.mem_live.mpr (a.forest.fits.positive k i hi)))).ne' z
  exact Or.inr ⟨J,K,h,o.aug.2.2⟩

end NR15.Flag.Consent
