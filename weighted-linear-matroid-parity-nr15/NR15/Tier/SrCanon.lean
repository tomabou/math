import NR15.Tier.SrPinned

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Small.Screen.Archive
open NR53 NR53.Phys NR53.Phys.Reader NR53.Phys.Reader.Collect
open NR53.Phys.Reader.Collect.Balance Roll Finset Matrix
open NR53.Front NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Fold
open NR53.Branched NR53.Branched.Reduce NR53.Repair.Actual
open scoped Classical
variable {F : Type} [Field F] {n a k m e j q b p : ℕ}
  {z : Roll.Layer F} {i : Fin n} {h : Pile F} {s : ℤ}
  {x y : Slip F (Fin n)} {xs ys us vs : List (Slip F (Fin n))}
  {t u : Replace.Packet F} {ι : Type*} {f : ℤ → F}
variable {d : Front.Data F}

def foot (j : ℕ) (h : Pile F) := if h.2.1 = 0 then j else (h.2.2 0).2.1

theorem foot_pop (b : 0 < h.2.1) :
    foot (Pile.top h).2.1 (Pile.pop h) = foot j h := by
  simp only [foot,Pile.pop,ite_eq_right b.ne']
  by_cases e : h.2.1 - 1 = 0
  · simp [Pile.top,Pile.datum,e]
  erw [ite_eq_right e]

theorem foot_add (h : Pile F) (w j : ℕ) (v : F) (d : Front.Data F) (i q : ℕ) :
    foot q (Pile.add h w j v d i) = foot j h := by
  simp only [foot,Pile.add,store]
  by_cases e : h.2.1 = 0
  · simp [e]
  simp [e,Ne.symm e]

def fill (d : Front.Data F) (x : FrameAt F) : FrameAt F :=
  (x.1,x.2.1,x.2.2.1,d,x.2.2.2.2)

def canon (d : Front.Data F) (h : Pile F) : Pile F :=
  (h.1,h.2.1,tab ((blankPile F).2.2 0) h.2.1 (fun i => fill d (h.2.2 i)))

theorem canon_prefix (d : Front.Data F) (p : j ≤ h.2.1) :
    Pile.prefixAt (canon d h) j = Pile.prefixAt h j := by
  cases j with
  | zero => rw [Pile.prefix_zero,Pile.prefix_zero]
  | succ j =>
    simp only [Pile.prefix_succ,Pile.prefix_succ,canon,tab_in _ _ (show j < h.2.1 from p)]
    rfl

theorem canon_flat (d : Front.Data F) (v : TrueDepth h) (b : h.2.1 = 0) :
    canon d h = blankPile F := by
  refine Prod.ext (v.head.mpr b) (Prod.ext b ?_)
  funext i
  simpa only [canon,tab_out _ _ (show h.2.1 ≤ i by omega)] using (show (blankPile F).2.2 0 = (blankPile F).2.2 i from rfl)

theorem canon_push (d : Front.Data F) (v : Pile.Sums i.val h) (b : 0 < h.2.1) :
    Pile.add (canon d (Pile.pop h)) h.1 (Pile.top h).2.1 (Pile.top h).2.2.1 d i.val =
      canon d h := by
  let r := h.2.1 - 1
  have e : r + 1 = h.2.1 := Nat.sub_add_cancel b
  have l : r < h.2.1 := Nat.sub_lt b Nat.one_pos
  have s : (h.2.2 r).2.2.2.2 = Pile.accumulate (canon d (Pile.pop h)) i.val
      (Pile.top h).2.1 (Pile.top h).2.2.1 := by
    rw [Pile.accumulate,show (canon d (Pile.pop h)).2.1 = (Pile.pop h).2.1 from rfl,canon_prefix _ le_rfl,← Pile.prefix_succ h r]
    exact v _ l
  refine Prod.ext rfl (Prod.ext e ?_)
  funext k
  change store (tab _ r (fun k => fill d (h.2.2 k))) r _ k =
    tab _ h.2.1 (fun k => fill d (h.2.2 k)) k
  by_cases y : k = r
  · subst k
    rw [store_same,tab_in _ _ l,fill,s]
    rfl
  rw [store,ite_eq_right y]
  by_cases x : k < r
  · rw [tab_in _ _ x,tab_in _ _ (x.trans l)]
  rw [tab_out _ _ (by omega : r ≤ k),tab_out _ _ (by omega : h.2.1 ≤ k)]

end NR15.Small.Screen.Archive

