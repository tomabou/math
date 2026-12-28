import GMP.Tour.History.Contact
import GMP.Tour.History.Prefix

/-!
# Binary carries when a new tour is appended

After writing the unit interval, scan the bit positions in increasing
order. At a carry, join the two immediately preceding intervals of that
length. All other columns receive empty directories.
-/

namespace GMP.Tour.History

open GMP.Cost GMP.Reduction.ArrayCode

abbrev Params := ℕ × ℕ × ℕ
abbrev Level := ℕ × Store
abbrev Plan := Bool × ℕ × ℕ × ℕ

def address (bits s i : ℕ) :=
  Cost.bind (Cost.add bits 1) fun row =>
  Cost.bind (Cost.sub s 1) fun prev =>
  Cost.bind (Cost.mul prev row) fun base =>
  Cost.add base i

def plan (bits s i width : ℕ) : Run Plan :=
  Cost.bind (Cost.mul width 2) fun twice =>
  Cost.bind (Cost.mod s twice) fun rem =>
  Cost.bind (Cost.eq rem 0) fun use =>
  Cost.bind (Cost.sub s width) fun mid =>
  Cost.bind (address bits mid i) fun left =>
  Cost.bind (address bits s i) fun right =>
  ret (use,twice,left,right)

def construct (a : Store) (L bits : ℕ) (p : Plan) :=
  branch (ret p.1)
    (fun _ => join a p.2.2.1 p.2.2.2 L bits)
    (fun _ => fresh ())

def step (q : Params) (i : ℕ) (z : Level) :=
  Cost.bind (plan q.2.1 q.2.2 i z.1) fun p =>
  Cost.bind (construct z.2 q.1 q.2.1 p) fun x =>
  keep p.2.1 (appendCell (z.2,x))

def extend (q : Params) (a : Store) (x : Atlas) :=
  Cost.bind (appendCell (a,x)) fun done =>
  Cost.bind (loop q.2.1 (step q) (1,done)) fun z => ret z.2

section Syntax

variable {E F : Type} [Field F] [DecidableEq F] {L bits : E → ℕ} {p : E → Plan}

theorem checkedConstruct (hl : View F L) (ht : View F bits) (hp : View F p) :
    Checked F (fun z : E × Store => keep z (construct z.2 (L z.1) (bits z.1) (p z.1))) := by
  unfold construct
  apply branchKeep
  · exact .value .bit (.fst (.comp (.fst .arg) hp))
  · have yes := checkedJoin (.fst (.snd (.snd hp))) (.snd (.snd (.snd hp))) hl ht
    exact yes
  exact .input (.save .unit (.lit .unit ())) (.frame checkedFresh)

private theorem checkedWrite {Y : Type} {f : E → Store → Run Atlas}
    {out : E → Y × ℕ} (m : Move F out)
    (h : Checked F (fun z : E × Store => keep z (f z.1 z.2))) :
    Checked F (fun z : E × Store => keep (out z.1).1
      (Cost.bind (f z.1 z.2) fun x => keep (out z.1).2 (appendCell (z.2,x)))) := by
  have action := Checked.input (.comp .assoc (.split m .arg)) (Checked.frame checkedAppend)
  exact .pipe h (.output action .assoc)

theorem checkedStep : Checked F (fun z : ℕ × Params × Level =>
    keep z.2.1 (step z.2.1 z.1 z.2.2)) := by
  unfold step
  apply letKeep
  · certify_cost
  let X := ((ℕ × Params) × ℕ) × Plan
  have par : View F (fun z : X => z.1.1.2) := by certify_cost
  have use := checkedConstruct (.fst par) (.fst (.snd par)) (.snd .arg)
  have keepPair : Move F (fun z : X => (z.1.1.2,z.2.2.1)) := by certify_cost
  have mv : Move F (fun z : (ℕ × Params × Level) × Plan =>
      ((((z.1.1,z.1.2.1),z.1.2.2.1),z.2),z.1.2.2.2)) := by certify_cost
  exact .input mv (checkedWrite (f := fun z a => construct a z.1.1.2.1 z.1.1.2.2.1 z.2) keepPair use)

theorem checkedExtend : Checked F (fun z : Params × Store × Atlas =>
    keep z.1 (extend z.1 z.2.1 z.2.2)) := by
  have body := checkedLoop (F := F) (E := Params) (S := Level) (body := fun i p => step p i)
    (.fst (.snd .arg)) checkedStep
  have mv : Move F (fun z : Params × Store => (z.1,1,z.2)) := by certify_cost
  exact .pipe (.frame checkedAppend)
    (.pipe (.input mv body) (.value (.split .arg .snd)))

end Syntax

theorem address_eq (bits s i : ℕ) : address bits s i = (slot bits s i,7) := rfl

theorem plan_eq (bits s i width : ℕ) : plan bits s i width =
    ((decide (width*2 ∣ s),width*2,slot bits (s-width) i,slot bits s i),24) := by
  simp only [plan,Cost.bind,Cost.mul,Cost.mod,Cost.eq,Cost.sub,address_eq,ret,Nat.dvd_iff_mod_eq_zero]
  rfl

theorem step_eq (L bits s i width : ℕ) (a : Store) :
    let p := (decide (width*2 ∣ s),width*2,slot bits (s-width) i,slot bits s i)
    let z := construct a L bits p
    step (L,bits,s) i (width,a) = ((width*2,a.push z.1),z.2+30) := by
  simp only [step,Cost.bind,plan_eq,keep,appendCell]
  exact Prod.ext rfl (by dsimp; omega)

end GMP.Tour.History
