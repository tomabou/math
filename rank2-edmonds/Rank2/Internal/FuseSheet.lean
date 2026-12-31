import Rank2.Internal.Counters
import Rank2.Internal.FuseWrite

/-! The companion table stores current representatives as integer
indices. A zero weight is the liveness bit, so no additional Boolean
table is required. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Fuse
open Flat Large Large.Flow Code Run
open Internal (Cost Low)
variable {m w h : ℕ} {K : Type} [Field K] [DecidableEq K]
  {H : Flat m K} {R : Route m} {g : Gauge K} {c : K} {t : Ends m} {d : Change m}
  {i j : Line m} {s : Bool} {L : List (Line m)} {W : Wire}


abbrev Roots (m : ℕ) := Table (Line m) Index
abbrev Sheet (m : ℕ) := Both (Tape m) (Roots m)

def roots (R : Route m) : Roots m K := fun i => index (R.root i)

def sheet (H : Flat m K) (t : Ends m) (c : K) (d : Change m) (L : List (Line m)) :
    Sheet m K := (data H t c d L,roots (piece H.toRoute d L))

def start (R : Route m) : Code (Arg m) (Sheet m) :=
  .pair (.pair .arg .fst) (.tab (fun i => .number (index (R.root i))))

theorem start_ok (hr : Ready g h H t c) (d : Change m) :
    Cost g (start H.toRoute) (H.wt,c) (sheet H t c d []) (6*m) (tax m h) := by
  have ha := Cost.arg (input_low hr)
  have hb := Cost.table (fun i => Cost.number g (A:=Arg m) (H.wt,c) (index (H.root i)))
  unfold sheet data
  rw [piece_nil,weights_nil]
  exact ((ha.pair hr.left).pair hb).weaken (by simp [Line]; omega)
    (by have := ticket m h;omega)

def matchRoot (i j : Line m) : Code (Sheet m) Flag :=
  let a : Code (Sheet m) Index := .atIdx .snd i
  let b : Code (Sheet m) Index := .number (index j)
  Tests.both (.le a b) (.le b a)

theorem matchRoot_ok (g : Gauge K) (u : Tape m K) (R : Route m) (i j : Line m) :
    Tests (matchRoot i j) (height g) (u,roots R) (R.root i = j) 10 0 := by
  have ha := (Cost.snd (A:=Tape m) (B:=Roots m) u (g:=g) (h:=0) (y:=roots R)
    (fun _ => trivial)).get i
  have hb := Cost.number g (A:=Sheet m) (u,roots R) (index j)
  apply ((Tests.le ha.run hb.run).and (Tests.le hb.run ha.run)).iff
  change (index (R.root i) ≤ index j ∧ index j ≤ index (R.root i)) ↔ _
  rw [← le_antisymm_iff,index_injective.eq_iff]

def write (t : Ends m) (d : Change m) (i : Line m) : Code (Sheet m) (Sheet m) :=
  .pair (.seq .fst (amend t d i)) (.write .snd (.addr i) (.number (index d.j)))

omit [Field K] [DecidableEq K] in
theorem roots_set :
    roots (K:=K) (setOne R d i) = Function.update (roots R) i (index d.j) := by
  funext a;by_cases he : a = i <;> simp [roots,setOne,he]

theorem write_ok (hr : Ready g h H t c) (hi : H.root i = d.i) :
    Cost g (write t d i) (sheet H t c d L) (sheet H t c d (i::L)) 15 (tax m h) := by
  let X := data H t c d L
  let Y := roots (K:=K) (piece H.toRoute d L)
  have ha : Low g (tax m h) (Tape m) X := ⟨input_low hr,out_low hr⟩
  have hb : Low g 0 (Roots m) Y := fun _ => trivial
  have hw := (Cost.fst (D:=Roots m) ha Y).seq (amend_ok hr hi)
  have hv := Keys.store (Cost.snd (A:=Tape m) X hb)
    (Cost.addr g _ i) (Cost.number g _ (index d.j))
  unfold sheet
  rw [piece_set hi,roots_set]
  exact (hw.pair hv).weaken le_rfl (by omega)

end Rank2.Local.Fuse
