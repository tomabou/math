import Rank2.Internal.PeelCommit

/-! One cursor step, bounded independently of the number of rows. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Peel.Machine
open Rank2.Internal
variable {n : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {G : Graph n} {x : State n}

def column (o : Fin n) : Step n :=
  let i : Read n := .bounded (now n) o
  .cond (stale (.seq .snd .fst) i) (force o i (tomorrow n)) (skip n)

theorem column_ok (g : Gauge K) (h : x.Valid G) (o : Fin n) :
    Cost g (column o) (desk G x) (file G (State.column G o x)) 843 0 := by
  have hi := bounded (now_ok g G x) o
  have ht := stale_ok (tail g G x).left hi
  unfold State.column
  dsimp only
  split
  · next hf =>
    exact (ht.pos hf (force_ok h hf o hi (tomorrow_ok g G x))).weaken (by decide) le_rfl
  next hn =>
    exact (ht.neg hn (skip_ok g G x)).weaken (by decide) le_rfl

def row (o : Fin n) : Step n :=
  let r : Read n := .bounded (.minus (now n) (.number n)) o
  let f : Code (Desk n) (Rank2.Mask n) :=
    .seq (.seq (.seq (.seq .snd .fst) .fst) .snd) .fst
  .cond (f.read r) (commit (.read (.seq .fst .fst) r) r (tomorrow n)) (skip n)

theorem row_ok (g : Gauge K) (G : Graph n) (x : State n) (o : Fin n) :
    Cost g (row o) (desk G x) (file G (State.row G o x)) 779 0 := by
  have hr := bounded ((now_ok g G x).minus (Cost.number _ _ n)) o
  have hi := (head g G x).left.read hr
  have ht := Tests.make ((tail g G x).left.left.right.left.read hr) Iff.rfl
  unfold State.row
  dsimp only
  split
  · next hf =>
    exact (ht.pos hf (commit_ok hi hr (tomorrow_ok g G x) hf)).weaken (by decide) le_rfl
  next hn =>
    exact (ht.neg hn (skip_ok g G x)).weaken (by decide) le_rfl

def advance (o : Fin n) : Step n :=
  let marker : Code (Desk n) (Both Flag (Vertex n)) := .seq (.seq .snd .snd) .snd
  .cond (marker.seq .fst) (force o (marker.seq .snd) (now n))
    (.cond (.le (.number n) (now n)) (row o) (column o))

theorem advance_ok (g : Gauge K) (h : x.Valid G) (o : Fin n) :
    Cost g (advance o) (desk G x) (file G (State.advance G o x)) 847 0 := by
  have hm := (tail g G x).right.right
  have ht := Tests.make hm.left Iff.rfl
  have hc := (Cost.number _ _ n).le (now_ok g G x)
  unfold State.advance
  split
  · next hf =>
    exact (ht.pos hf (force_ok h (h.forced hf) o hm.right (now_ok g G x))).weaken
      (by decide) le_rfl
  next hn =>
    split
    · next he =>
      exact (ht.neg hn (hc.pos he (row_ok g G x o))).weaken (by decide) le_rfl
    next he =>
      exact (ht.neg hn (hc.neg he (column_ok g h o))).weaken (by decide) le_rfl

end Rank2.Peel.Machine
