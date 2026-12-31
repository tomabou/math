import Rank2.Online.Address
import Rank2.Internal.FuseSheet

/-! One linear sweep of a roots-and-weights table. Each address is
visited once, so its root at the time it is read is the original one. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Fuse
open Flat Large Large.Flow Code Run
open Internal (Cost Low)
variable {m w h : ℕ} {K : Type} [Field K] [DecidableEq K]
  {H : Flat m K} {R : Route m} {g : Gauge K} {c : K} {t : Ends m} {d : Change m}
  {i j : Line m} {s : Bool} {L : List (Line m)} {W : Wire}


def walk (R : Route m) (t : Ends m) (d : Change m) :
    List (Line m) → Flow (Sheet m) (Sheet m) (Route m)
  | [] => ret R
  | i::L => (walk R t d L).bind fun Y =>
    test (matchRoot i d.i) (exec (write t d i) (setOne Y d i)) (ret Y)

theorem walk_ok (hr : Ready g h H t c) (d : Change m) (hu : L.Nodup) :
    Holds (walk H.toRoute t d L) (height g) (sheet H t c d []) (sheet H t c d L)
      (piece H.toRoute d L) (26*L.length) (tax m h) := by
  induction L with
  | nil =>
    rw [walk,piece_nil]
    exact (ret_spec ..).weaken (Nat.zero_le _) (Nat.zero_le _)
  | cons i L ih =>
    obtain ⟨hn,hl⟩ := List.nodup_cons.mp hu
    have ht := matchRoot_ok g (data H t c d L) (piece H.toRoute d L) i d.i
    have ha : (piece H.toRoute d L).root i = H.root i := by simp [piece,hn]
    rw [ha] at ht
    rw [walk,List.length_cons]
    by_cases he : H.root i = d.i
    · rw [piece_set he]
      exact ((ih hl).bind (test_yes (ht.yes he)
        (exec_spec (write_ok (L:=L) hr he).run _))).weaken (by omega) (by omega)
    have hy : sheet H t c d (i::L) = sheet H t c d L := by
      unfold sheet data; rw [weights_skip he,piece_skip he]
    rw [hy,piece_skip he]
    exact ((ih hl).bind (test_no (ht.no he) (ret_spec ..))).weaken (by omega) (by omega)

def run (R : Route m) (t : Ends m) (d : Change m) : Flow (Arg m) (Weights m) (Route m) :=
  ((walk R t d (Online.ordered Finset.univ)).pre (start R)).post fun _ => .seq .fst .snd

theorem run_ok (hr : Ready g h H t c) (d : Change m) :
    Holds (run H.toRoute t d) (height g) (H.wt,c) (H.applyChange t c d).wt
      (H.toRoute.move d.i d.j d.off) (58*m) (tax m h) := by
  let L : List (Line m) := (Online.ordered Finset.univ)
  have hw := walk_ok hr d (show L.Nodup from Online.nodup_ordered _)
  have hf : Meets ((.seq .fst .snd : Code (Sheet m) (Weights m)).run (height g)
      (sheet H t c d L)) (weights H t c d L) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have he := (hw.pre (start_ok hr d).run).post (f:=fun _ => .seq .fst .snd) hf
  dsimp only [L] at he
  rw [weights_all,piece_all,Online.length_ordered,Finset.card_univ] at he
  exact he.weaken (by simp [Line];omega) (by omega)

end Rank2.Local.Fuse
