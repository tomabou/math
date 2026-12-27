import WLMI.BodyHeight.GatePrices
import WLMI.BodyHeight.Pricing

/-! # Price tables for the light and dense return paths -/
noncomputable section
namespace WLMI.BodyHeight
open History Twin WeightBits
variable {w : Fin n → ℚ} {u d m q k r l : ℕ} {L : List Event} {x : V}
  {K : Type} [Field K] [DecidableEq K]

theorem scatter_tame {A : Buffer.Store K (Option (Fin m)) q (100*(k+1)*q) (100*(k+1))}
    (h : SafeStore w u d A) : Tame w u d (tree (Scatter.code A).program) := by
  apply Tame.seq _ h.unload
  apply Tame.fold
  · apply Tame.seq _ h.make
    exact plain_tame rfl
  · apply Tame.option
    · exact plain_tame rfl
    · exact plain_tame rfl
    · apply Tame.seq _ h.change
      exact plain_tame rfl

theorem place_tame (hn : 0 < q) : Tame w u d (tree (Far.placeCode (K:=K) hn).program) :=
  scatter_tame (balanced _ _ _)

theorem thin_output (hn : 0 < q) (hs : Segment w u d L)
    (h1 : Args (Level w u L d) x.snd.snd.snd.fst.snd) :
    Segment w u d (L ++ ev (tree (Far.outputCode (K:=K) hn).program) x) := by
  apply Segment.seq
  apply Mark.segment
    (m:=.pair (.pair .any (.pair .any (.pair .any (.pair (.pair .any .known) .any)))) .any)
  · rfl
  · change Mark.Holds _ _ (out (.pair _ _) _)
    rw [out_pair]
    exact ⟨⟨trivial,⟨trivial,⟨trivial,⟨⟨trivial,h1.extend _⟩,trivial⟩⟩⟩⟩,trivial⟩
  · apply Segment.pair
    apply Segment.seq
    apply plain_segment rfl
    apply Segment.seq
    apply (place_tame (K:=K) hn).after
    exact plain_segment rfl (plain_segment rfl hs)

def factorScale (k : ℕ) (c : Twin.Tree) : Twin.Tree :=
  .seq (.pair (powTree k) c) (.atom .rtimes)

theorem scale_code {X : Type} {f : X → ℝ} {t : ℕ} (p : Model.Build K f t) (k : ℕ)
    (h : Tame w u d (tree p.program)) (hd : 1 ≤ d) :
    Tame w u d (tree (Model.Build.rt (Flag.powerOfTwo k) p).program) :=
  ((power_factor (K:=K) (X:=X) k).mono hd).knownL h (.inl rfl)

theorem feed (j : ℕ) :
    Tame w u 1 (tree (Copanel.feedCode (K:=K) (n:=q) (r:=r) (l:=l) j).program) := by
  apply Tame.pair
  · exact plain_tame rfl
  · apply Tame.pair
    · apply scale_code _ j _ le_rfl
      exact plain_tame rfl
    · exact plain_tame rfl

theorem publication (j : ℕ) (hs : Segment w u d L) (hd : 1 ≤ d)
    (hy : Args (Level w u L d) x.snd.snd.snd.fst.snd.fst.snd) :
    Segment w u d (L ++ ev (tree (Flag.publishCode (K:=K) (n:=q) j).program) x) := by
  apply Segment.seq
  apply plain_segment rfl
  apply Segment.pair
  apply Tame.after
  · apply scale_code _ j _ hd
    exact plain_tame rfl
  · apply Segment.seq
    apply digit_output (plain_segment rfl hs)
    change Args _ (out (.pair _ (.pair _ _)) _).snd.snd.snd.snd.fst.snd.fst.snd
    rw [out_pair,Value.snd,out_pair,Value.snd]
    exact hy.extend _

theorem give (j : ℕ) (hs : Segment w u d L) (hd : 1 ≤ d)
    (hy : Args (Level w u L d) x.snd.snd.snd.fst.snd) :
    Segment w u d (L ++ ev (tree (Copanel.giveCode (K:=K) (n:=q) (r:=r) (l:=l) j).program) x) := by
  apply Segment.seq
  apply plain_segment rfl
  apply Segment.pair
  apply Tame.after
  · apply scale_code _ j _ hd
    exact plain_tame rfl
  · apply Segment.seq
    apply header_output (plain_segment rfl hs)
    change Args _ (out (.pair _ (.pair _ _)) _).snd.snd.snd.fst.snd
    rw [out_pair,Value.snd,out_pair,Value.snd]
    exact hy.extend _

theorem give_thin (hn : 0 < q) (j : ℕ) (hs : Segment w u d L) (hd : 1 ≤ d)
    (hy : Args (Level w u L d) x.snd.snd.snd.fst.snd)
    (hlog : Tame w u d (tree (Far.noteCode (K:=K) hn).program)) :
    Segment w u d (L ++ ev (tree (Far.giveCode (K:=K) (r:=r) (l:=l) hn j).program) x) := by
  apply Segment.seq
  apply hlog.after
  apply Segment.pair
  apply Tame.after
  · apply scale_code _ j _ hd
    exact plain_tame rfl
  · apply Segment.seq
    apply thin_output hn (plain_segment rfl hs)
    change Args _ (out (.pair _ (.pair _ _)) _).snd.snd.snd.fst.snd
    rw [out_pair,Value.snd,out_pair,Value.snd]
    exact hy.extend _

end WLMI.BodyHeight
