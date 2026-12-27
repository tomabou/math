import WLMI.ColorHeight.FarPlain
import WLMI.ColorHeight.RankSources
import WLMI.Blocking.FarPublish

/-! # The actual sparse price readout through the sorter and scatter table -/
noncomputable section
namespace WLMI.ThreadBits.Laws
open History BodyHeight WLMI.Flag Twin
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
  {k n j r l : ℕ} {x : V}

theorem far_output (L : Laws C) (hn : 0 < n) (hy : Args (Priced k) x.snd.snd.snd.fst.snd) :
    C.safe k (tree (Far.outputCode (K:=K) hn).program) x := by
  apply C.seq
  · apply C.pair
    · exact C.free rfl
    · apply C.seq
      · apply C.seq
        · exact C.free rfl
        · exact C.free (Orders.place hn)
      · exact C.free rfl
  · apply L.checked
      (m:=.pair (.pair .any (.pair .any (.pair .any (.pair (.pair .any .known) .any)))) .any)
      _ _ rfl rfl
    change Mark.Holds _ _ (C.out (.pair (.atom .copy) _) x)
    rw [C.out_pair,C.out_copy]
    exact ⟨⟨trivial,⟨trivial,⟨trivial,⟨⟨trivial,hy⟩,trivial⟩⟩⟩⟩,trivial⟩

theorem far_give (L : Laws C) (hn : 0 < n) (j : ℕ) (hj : j ≤ k)
    (hy : Args (Priced k) x.snd.snd.snd.fst.snd) :
    C.safe k (tree (Far.giveCode (K:=K) (r:=r) (l:=l) hn j).program) x := by
  apply C.seq
  · apply C.pair
    · apply C.seq (C.free rfl)
      apply L.far_output hn
      threadOut C
      exact hy
    · apply L.scaled _ j hj
      exact C.free rfl
  · exact C.free (Orders.note hn)

theorem far_payout (L : Laws C) (hn : 0 < n) (j : ℕ) (hj : j ≤ k)
    (hy : Args (Priced k) x.snd.snd.snd.snd.fst.snd) :
    C.safe k (tree (Far.payout (K:=K) (r:=r) (l:=l) hn j).program) x := by
  apply C.seq (C.free rfl)
  apply L.far_give hn j hj
  threadOut C
  exact hy

theorem far_feed (L : Laws C) (j : ℕ) (hj : j ≤ k) :
    C.safe k (tree (Far.feedCode (K:=K) (n:=n) (r:=r) (l:=l) j).program) x := by
  apply C.pair (C.free rfl)
  exact L.feed j hj

end WLMI.ThreadBits.Laws
