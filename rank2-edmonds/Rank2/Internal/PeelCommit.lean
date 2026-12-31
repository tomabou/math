import Rank2.Internal.PeelBoard

/-! Updating the unique pending column after a forced or an arbitrary
removal. All operand fetches, including repeated ones, are charged. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Peel.Machine
open Rank2.Internal

variable {n : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {i r o : Fin n} {G : Graph n} {x : State n} {b u v w : ℕ}

def desk (G : Graph n) (x : State n) : Desk n K := (network G,file G x)

theorem head (g : Gauge K) (G : Graph n) (x : State n) :
    Cost g (.fst : Code (Desk n) (Network n)) (desk G x) (network G) 0 0 :=
  Cost.fst (net_low g G) _

theorem tail (g : Gauge K) (G : Graph n) (x : State n) :
    Cost g (.snd : Code (Desk n) (File n)) (desk G x) (file G x) 0 0 :=
  Cost.snd _ (file_low g G x)

abbrev Read (n : ℕ) := Code (Desk n) (Vertex n)
abbrev Timer (n : ℕ) := Code (Desk n) Index
abbrev Step (n : ℕ) := Code (Desk n) (File n)

def now (n : ℕ) : Timer n := .seq (.seq .snd .snd) .fst

def tomorrow (n : ℕ) : Timer n := .plus (now n) (.number 1)

theorem now_ok (g : Gauge K) (G : Graph n) (x : State n) :
    Cost g (now n) (desk G x) x.time 0 0 :=
  (tail g G x).right.left

theorem tomorrow_ok (g : Gauge K) (G : Graph n) (x : State n) :
    Cost g (tomorrow n) (desk G x) (x.time+1) 2 0 :=
  (now_ok g G x).plus (Cost.number _ _ 1)

variable {I R : Read n} {T : Timer n}

def commit (I R : Read n) (T : Timer n) : Step n :=
  let d := assign .fst (.seq .snd .fst) I R
  let j := other .fst I R
  .pair d (.pair T (.pair (stale d j) j))

theorem commit_ok (hi : Cost g I (desk G x) i u 0) (hr : Cost g R (desk G x) r v 0)
    (ht : Cost g T (desk G x) b w 0) (he : x.lane.rows r = true) :
    Cost g (commit I R T) (desk G x) (file G (State.commit G x i r b))
      (16*u+100*v+w+291) 0 := by
  have hd := assign_ok (head g G x) (tail g G x).left hi hr he
  have hj := other_ok (head g G x) hi hr
  have hf := (stale_ok hd hj).flag _ decide_eq_true_iff
  exact (hd.pair (ht.pair (hf.pair hj))).weaken (by omega) le_rfl

def force (o : Fin n) (I : Read n) (T : Timer n) : Step n :=
  let s : Code (Desk n) (Score n) := .seq (.seq .snd .fst) .snd
  commit I (.bounded ((s.read I).seq .snd) o) T

theorem force_ok (h : x.Valid G) (he : x.lane.Forced G i) (o : Fin n)
    (hi : Cost g I (desk G x) i u 0) (ht : Cost g T (desk G x) b w 0) :
    Cost g (force o I T) (desk G x) (file G (State.force G o x i b))
      (116*u+w+591) 0 := by
  obtain ⟨σ,hs⟩ := h.possible
  have hr := bounded (((tail g G x).left.right.read hi).right) o
  have hl : x.lane.rows (State.addr o (x.lane.total G i)) = true := by
    rw [State.addr_eq (hs.unique he.1 he.2),hs.alive,he.1]
  exact (commit_ok hi hr ht hl).weaken (by omega) le_rfl

def skip (n : ℕ) : Step n :=
  .pair (.seq .snd .fst) (.pair (tomorrow n) (.seq (.seq .snd .snd) .snd))

theorem skip_ok (g : Gauge K) (G : Graph n) (x : State n) :
    Cost g (skip n) (desk G x) (file G x.skip) 2 0 :=
  (tail g G x).left.pair ((tomorrow_ok g G x).pair (tail g G x).right.right)

end Rank2.Peel.Machine
