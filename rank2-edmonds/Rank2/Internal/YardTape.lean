import Rank2.Internal.YardStep
import Rank2.Internal.Counters

/-! The table of first pointers, table of next pointers, and table of
lengths are initialized and maintained by elementary writes. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Round.Yard
open Internal Large Large.Flow
variable {m d k h : ℕ} {i j : Fin m} {K : Type} [Field K] [DecidableEq K]
  {C : Route m} {H : Flat m K} {g : Gauge K} {L : List (Fin m)}
variable {u : Buckets m}

abbrev Addresses (m : ℕ) := Table (Fin m) Index
abbrev Tape (m : ℕ) :=
  Both (Flat.Weights m) (Both (Addresses m) (Both (Addresses m) (Addresses m)))

def tape (w : Line m → K) (u : Buckets m) : Tape m K :=
  (w,u.first,u.next,fun i => (u.start i).card)

def setup (m : ℕ) : Code (Flat.Weights m) (Tape m) :=
  let zeros : Code (Flat.Weights m) (Addresses m) := .tab fun _ => .number 0
  .pair .arg (.pair zeros (.pair zeros zeros))

theorem setup_ok (hw : ∀ i, height g (H.wt i) ≤ h) :
    Cost g (setup m) H.wt (tape H.wt (empty m)) (9*m) h := by
  have hz := Cost.table (fun _ : Fin m => Cost.number (A:=Flat.Weights m) g H.wt 0)
  rw [Fintype.card_fin] at hz
  have h₀ := Cost.arg (A:=Flat.Weights m) (x:=H.wt) (g:=g) (h:=h) hw
  exact (h₀.pair (hz.pair (hz.pair hz))).weaken (by omega) (by omega)

theorem current (hw : ∀ i, height g (H.wt i) ≤ h) (u : Buckets m) :
    Cost g (.arg : Code (Tape m) (Tape m)) (tape H.wt u) (tape H.wt u) 0 h :=
  Cost.arg ⟨hw,fun _ => trivial,fun _ => trivial,fun _ => trivial⟩

def push (i j : Fin m) : Code (Tape m) (Tape m) :=
  let heads : Code (Tape m) (Addresses m) := .seq (.seq .arg .snd) .fst
  let next : Code (Tape m) (Addresses m) := .seq (.seq (.seq .arg .snd) .snd) .fst
  let lengths : Code (Tape m) (Addresses m) := .seq (.seq (.seq .arg .snd) .snd) .snd
  .pair (.seq .arg .fst)
    (.pair (.write heads (.addr j) (.number (i.val+1)))
      (.pair (.write next (.addr i) (.atIdx heads j))
        (.write lengths (.addr j) (.plus (.atIdx lengths j) (.number 1)))))

theorem push_ok (hw : ∀ r, height g (H.wt r) ≤ h) (hi : i ∉ u.start j) :
    Cost g (push i j) (tape H.wt u) (tape H.wt (add u i j)) 13 h := by
  have he : (fun r => ((add u i j).start r).card) =
      Function.update (fun r => (u.start r).card) j ((u.start j).card+1) := by
    funext r
    by_cases hr : r = j
    · simp [hr,add,hi]
    simp [add,hr]
  unfold tape
  rw [he]
  have hc := current hw u
  have ha := hc.right.left
  have hb := hc.right.right.left
  have hn := hc.right.right.right
  have hp := ha.set (Cost.addr _ _ j) (Cost.number _ _ (i.val+1))
  have hq := hb.set (Cost.addr _ _ i) (ha.get j)
  have hr := hn.set (Cost.addr _ _ j) ((hn.get j).plus (Cost.number _ _ 1))
  exact (hc.left.pair (hp.pair (hq.pair hr))).weaken (by decide) (by omega)

end Rank2.Local.Round.Yard
