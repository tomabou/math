import NR53.MinorPrepare
import NR53.EarlyCost

/-! Testing the at most two pivot rows of an incidence against an inactive row. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Transfer
open Reel NR53.Topology UMP.Shell UMP.Shell.TreeTransfer UMP.Restore
variable {X F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}

abbrev Relay := Arc × ℕ
abbrev Values (F : Type) := Grid F × Mem F
def zeroRelay : Relay := ((0,0),0)
theorem fixed_zeroRelay : Fixed F (fun _ : X => zeroRelay) :=
  ((Fixed.num 0).pair (.num 0)).pair (.num 0)

def Sheet.relay (s : Sheet F) (a : TreeTransfer.Answer s.C s.R) : Relay :=
  ((s.cc a.x,s.cc a.y),s.rc a.row)
def Sheet.castAnswer (s : Sheet F) (a : Option (TreeTransfer.Answer s.C s.R)) :=
  option zeroRelay s.relay a

structure Row (F : Type) [Field F] where
  s : Sheet F
  u : s.C → F
  vec : Mem F
  coeff : ∀ i, vec (s.cc i) = u i

def Row.raw (r : Row F) : Values F := (r.s.grid,r.vec)
def Row.check (r : Row F) (t : Ticket r.s.C r.s.R) :=
  r.s.castAnswer (inspect r.s.M r.u t)

structure Visit (F : Type) [Field F] extends Row F where
  t : Ticket s.C s.R
  few : t.rows.length ≤ 2

namespace Visit
def raw (i : Visit F) := (i.toRow.raw,i.s.slip i.t)
def test (z : (Values F × Slip) × ℕ) := good z.1.1.2 (z.1.1.1 z.2) z.1.2.1
def accept (i : Visit F) (r : i.s.R) :=
  decide (minor i.u (i.s.M r) i.t.x i.t.y ≠ 0)

theorem eval (i : Visit F) (r : i.s.R) :
    test (i.raw,i.s.rc r) = i.accept r := by
  simp only [test,raw,Row.raw,Sheet.slip,good,minor,i.coeff,i.s.entry,accept]
  rfl

def record (z : (Values F × Slip) × Opt ℕ) : Opt Relay :=
  if z.2.1 then (true,z.1.2.1,z.2.2) else (false,zeroRelay)

theorem paid :
    Paid F raw (fun i : Visit F => i.toRow.check i.t) (fun _ => 1) := by
  let v := Fixed.var (F := F) (X := (Values F × Slip) × ℕ)
  have t : Fixed F test := fixed_good v.fst.fst.snd (v.fst.fst.fst.get v.snd) v.fst.snd.fst
  have p : Paid F raw (fun i : Visit F => option 0 i.s.rc (i.t.rows.find? i.accept))
      (fun _ => 2) := by
    apply paid_find (l := fun i => i.t.rows) (f := fun i => i.s.rc) (q := accept)
      (fun _ => by norm_num) (fun i => by exact_mod_cast i.few) Paid.input.snd.snd
      ((Fixed.num 0).paid _ (fun _ => by norm_num)) t (fun i r _ => eval i r)
  let y := Fixed.var (F := F) (X := (Values F × Slip) × Opt ℕ)
  have w : Fixed F record := y.snd.fst.branch
    ((Fixed.bit true).pair (y.fst.snd.fst.pair y.snd.snd)) ((Fixed.bit false).pair fixed_zeroRelay)
  apply ((Paid.input.pair p).thenFixed w (fun _ => by norm_num)).grow
    2 (U := fun _ => 1) (by simp) |>.congr
  intro i
  unfold Row.check inspect
  change record (i.raw,_) = i.s.castAnswer ((i.t.rows.find? i.accept).map _)
  cases i.t.rows.find? i.accept <;> rfl
end Visit

end NR53.Transfer
