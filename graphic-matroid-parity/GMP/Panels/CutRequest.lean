import GMP.Panels.CutNotify
import GMP.Panels.Queue

/-!
# Exactly one update per newly chosen open terminal

The tally contains the greatest selected step, irrespective of the
order of visits to its records. A terminal is signaled only at its
first address. Policy S closes the owner immediately and needs no
permission update.
-/

namespace GMP.Panels.Cuts

open GMP.Cost GMP.Shell Colors Dispatch Stack Commit Ancestry

abbrev Signal := Bool × ℕ × Date
abbrev Tally := (Bool × Ledger) × Array RawAt

def signal (w : Tally) (m : Meta) (x : ℕ) : Signal :=
  let t := terminal w.1.2 m.shell
  let k := (m.level,(w.2[x/2]?.getD RawAt.blank).rank)
  (w.1.1 && decide (m.kind = 3) && !t.2.2 && decide (t.2.1 = x),m.shell,k)

def inspect (z : Tally × Book × ℕ) : Run Signal :=
  let x := z.2.2
  Cost.bind (Cost.read z.2.1.1.1 x Meta.blank) fun m =>
  Cost.bind (Cost.read z.1.1.2 m.shell vacant) fun t =>
  Cost.bind (Cost.div x 2) fun j =>
  Cost.bind (Cost.read z.1.2 j RawAt.blank) fun r =>
  Cost.bind (Cost.eq m.kind 3) fun unit =>
  Cost.bind (Cost.neg t.2.2) fun openNow =>
  Cost.bind (Cost.eq t.2.1 x) fun terminal =>
  Cost.bind (Cost.conj z.1.1.1 unit) fun a =>
  Cost.bind (Cost.conj a openNow) fun b =>
  Cost.bind (Cost.conj b terminal) fun on =>
  ret (on,m.shell,m.level,r.rank)

theorem inspect_expr : Expr Bit inspect := by certify_cost

theorem inspect_eq (w : Tally) (b : Book) (x : ℕ) :
    inspect (w,b,x) = (signal w (b.info x) x,20) := rfl

def Accepts (F : Forest) (G : Scheme F) (D : Dates) (s : Signal) :=
  s.1 = true → s.2.1 < G.count ∧ Advance F (G.ids s.2.1) (D s.2.1) s.2.2

def effect (D : Dates) (s : Signal) :=
  if s.1 then Function.update D s.2.1 s.2.2 else D

variable {S : Type} {n : ℕ} (q : Directory S)

def perform (z : Agenda S × Signal) : Run (Agenda S) :=
  branch (ret z.2.1) (fun _ => notify q (z.1,z.2.2)) (fun _ => ret z.1)

def check (z : (Tally × Agenda S) × ℕ) : Run (Tally × Agenda S) :=
  Cost.bind (inspect (z.1.1,z.1.2.2.2.2.1,z.2)) fun c =>
  frame (perform q) (z.1.1,z.1.2,c)

theorem perform_checked : Checked Bit (perform q) := by certify_cost [notify_checked q]
theorem check_checked : Checked Bit (check q) := by
  certify_cost [inspect_expr,Checked.frame (W := Tally) (perform_checked q)]

variable {q} {C : Catalog q n} {F : Forest} {G : Scheme F} {f : Map n}
  {D : Dates} {u : Mark n} {z : Agenda S} {s : Signal}

theorem StateOK.perform (ok : StateOK C G f D u z) (can : Accepts F G D s) :
    let t := Cuts.perform q (z,s)
    let D' := effect D s
    ∃ v, StateOK C G f D' v t.1 ∧ Effect C F f u v z.2 t.1.2 ∧
      t.2 + escrow C G D' v t.1 ≤ escrow C G D u z + 36 := by
  cases bit : s.1 with
  | false =>
    simp only [Cuts.perform,branch,ret,bit,Bool.false_eq_true,ite_false,effect]
    exact ⟨u,ok,ok.ready.refl,by omega⟩
  | true =>
    obtain ⟨lt,adv⟩ := can bit
    obtain ⟨v,good,change,pay⟩ := ok.notify lt adv
    simp only [Prod.mk.eta] at pay
    simp only [Cuts.perform,branch,ret,bit,ite_true,effect]
    exact ⟨v,good,change,by omega⟩

abbrev Hand (S : Type) := Tally × Agenda S

theorem StateOK.check (ok : StateOK C G f D u z) {w : Tally} {x : ℕ}
    (can : Accepts F G D (signal w (z.2.2.2.1.info x) x)) :
    let t := Cuts.check q ((w,z),x)
    let D' := effect D (signal w (z.2.2.2.1.info x) x)
    t.1.1 = w ∧ ∃ v, StateOK C G f D' v t.1.2 ∧ Effect C F f u v z.2 t.1.2.2 ∧
      t.2 + escrow C G D' v t.1.2 ≤ escrow C G D u z + 57 := by
  obtain ⟨v,good,change,pay⟩ := ok.perform can
  simp only [Cuts.check,Cost.bind,inspect_eq,frame,true_and]
  exact ⟨v,good,change,by omega⟩

end GMP.Panels.Cuts
