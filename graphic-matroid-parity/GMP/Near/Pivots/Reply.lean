import GMP.Near.Pivots.Entry
import GMP.Near.Replay.Menu

/-!
# Charging the two-column query

The same lookup is executed for a disabled column. Its code is
overwritten by the neutral code before the two copies are named.
-/

namespace GMP.Near.Pivots

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed
open GMP.Reduction.ArrayCode (keep)
open GMP.Near.Replay (Sheet Deck Ranks Letters Path Column)


attribute [local irreducible] code Replay.issue search

abbrev Signal := Bool × Token
abbrev Form := (Signal × Signal) × ℕ × ℕ
abbrev Broadcast := Bundle × Form

def lookup (b : Bool) (z : Broadcast) :=
  let s := if b then z.2.1.2 else z.2.1.1
  code false (z.1,s.2)

theorem checkedLookup (b : Bool) :
    Checked Bit (fun z => keep z (lookup b z)) := by
  have pre : Move Bit (fun z : Broadcast =>
      (z.2,z.1,(if b then z.2.1.2 else z.2.1.1).2)) := by
    cases b <;> simp only [Bool.false_eq_true,↓reduceIte] <;> certify_cost
  have post : Move Bit (fun z : Form × Bundle × Token => (z.2.1,z.1)) :=
    by certify_cost
  exact checkedFocus pre post (fun _ => rfl) (checkedCode false)

def look := Fixed.both (lookup false) (lookup true)
def request (z : Broadcast × Letters × Letters) : Replay.Question :=
  let x := if z.1.2.1.1.1 then z.2.1 else Replay.blank
  let y := if z.1.2.1.2.1 then z.2.2 else Replay.blank
  ((x,y),z.1.2.2)

def requestCode : Formula Bit request := by
  unfold request Replay.blank
  fixed_formula

def prepare (z : Broadcast) :=
  Cost.bind (look z) fun v => Cost.bind (requestCode.run (z,v)) ret

theorem checkedPrepare : Checked Bit (fun z => keep z (prepare z)) :=
  Replay.checkedVia (Fixed.checkedBoth (checkedLookup false) (checkedLookup true)) requestCode

def send (z : Broadcast × Replay.Question) := Replay.issue (z.1.1.1,z.2)
def broadcast := Fixed.pass prepare send

theorem checkedSend : Checked Bit (fun z => keep z (send z)) := by
  have pre : Move Bit (fun z : Broadcast × Replay.Question =>
      ((z.1.1.2,z.1.2),z.1.1.1,z.2)) := by certify_cost
  have post : Move Bit (fun z : ((Book × Book) × Form) × Replay.Trial =>
      (((z.2.1,z.1.1),z.1.2),z.2.2)) := by certify_cost
  exact checkedFocus pre post (fun _ => rfl) Replay.checkedIssue

theorem checkedBroadcast : Checked Bit (fun z => keep z (broadcast z)) :=
  checkedPass checkedPrepare checkedSend

end GMP.Near.Pivots

/-! # Supply of upper profiles -/

namespace GMP.Near.Pivots

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed
open GMP.Reduction.ArrayCode (keep)
open GMP.Near.Replay (Sheet Deck Ranks Letters Path Column)

variable {J : Type} {h : Path J} {p : Bundle} {x y : Column J} {u v : Signal} {r j : ℕ}
attribute [local irreducible] code Replay.issue search


def Loud (h : Path J) (p : Bundle) (x : Column J) (u : Signal) :=
  u.1 = x.1 ∧ (x.1 = true → High h p x.2 u.2)

def line (p : Bundle) (u : Signal) : Letters :=
  if u.1 then (code false (p,u.2)).1 else Replay.blank

theorem Loud.supplied (s : Loud h p x u) (a : Loaded h p) :
    Replay.supplied h p.1.1 x (line p u) := by
  obtain ⟨_,run⟩ := letters_spec
  unfold Replay.supplied line
  rw [s.1]
  split
  next go =>
    have e := s.2 go
    exact ⟨e.live,((run a).1 e).1⟩
  exact rfl

theorem direct_bound : ∃ C : ℕ, ∀ {J : Type} {h : Path J} {p}, Loaded h p →
    ∀ t, (code false (p,t)).2 ≤ C*Replay.access p.1.1 := by
  obtain ⟨C,run⟩ := search_spec
  refine ⟨C,?_⟩
  intro J h p a t
  rw [code]
  exact (run a.low false t).2.trans_eq (by rw [a.exact.2.1.depth]; rfl)

def draft (p : Bundle) (u v : Signal) (r j : ℕ) : Replay.Question :=
  ((line p u,line p v),r,j)

theorem ready (s : Loud h p x u) (t : Loud h p y v) (a : Loaded h p)
    (ok : r < Replay.span p.1.1.1) : Replay.Good p.1 (draft p u v r j) :=
  ⟨(s.supplied a).fits,(t.supplied a).fits,ok⟩

theorem prepare_bound : ∃ C : ℕ, ∀ {J : Type} {h : Path J} {p}, Loaded h p →
    ∀ u v r j, let b := prepare (p,(u,v),r,j)
      b.1 = draft p u v r j ∧ b.2 ≤ C*Replay.access p.1.1 := by
  obtain ⟨C,run⟩ := direct_bound
  obtain ⟨A,mv⟩ := requestCode.bounded
  refine ⟨2*C+A+4,?_⟩
  intro J h p a u v r j
  have x := run a u.2
  have y := run a v.2
  have z := mv ((p,(u,v),r,j),(code false (p,u.2)).1,(code false (p,v.2)).1)
  have pos : 0 < Replay.access p.1.1 := Nat.succ_pos _
  have := Nat.mul_le_mul_left A pos
  simp only [prepare,look,lookup,Bool.false_eq_true,↓reduceIte,Fixed.both,Cost.bind,ret,
    requestCode.value]
  refine ⟨rfl,?_⟩
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2]
  omega

end GMP.Near.Pivots

/-! # The predicate selected by a checked broadcast -/

namespace GMP.Near.Pivots

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed
open GMP.Reduction.ArrayCode (keep)
open GMP.Near.Replay (Sheet Deck Ranks Letters Path Column)

variable {J : Type} {h : Path J} {p : Bundle} {x y : Column J} {u v : Signal} {r j : ℕ}
attribute [local irreducible] code Replay.issue search


structure Reply (h : Path J) (p : Bundle) (x y : Column J) (r j : ℕ)
    (c : Aggregate.Choice) : Prop where
  valid : ∀ b, Aggregate.copy c b < Replay.copies p.1.1.1
  ref : c.2 = j
  covered : ∀ w, Replay.accepts p.1 (Aggregate.copy c false) w ∨
    Replay.accepts p.1 (Aggregate.copy c true) w
  score : ∀ {f w b}, h.lower p.1.1.1 f → Replay.Last h p.1.1 f w (0,0) →
    Replay.flag b + Replay.bonus p.1.1 w r = Replay.column h x 0 f + Replay.column h y 0 f →
    (Replay.accepts p.1 (Aggregate.copy c b) w ↔
      Replay.column h x p.1.1.1 f + Replay.column h y p.1.1.1 f ≠ 0)

theorem Reply.of_sent {c} (a : Loaded h p) (s : Loud h p x u) (t : Loud h p y v)
    (o : Replay.Sent p.1 (draft p u v r j) c) : Reply h p x y r j c :=
  ⟨o.valid,o.ref,o.both,fun on l raw =>
    o.score a.exact on l (s.supplied a) (t.supplied a) raw⟩

attribute [local irreducible] prepare

theorem broadcast_spec : ∃ C : ℕ, ∀ {J : Type} {h : Path J} {p x y u v r j}, Loaded h p →
    Loud h p x u → Loud h p y v → r < Replay.span p.1.1.1 →
    let z := broadcast (p,(u,v),r,j)
    Reply h p x y r j z.1 ∧ z.2 ≤ C*Replay.access p.1.1 := by
  obtain ⟨A,a⟩ := prepare_bound
  obtain ⟨B,b⟩ := Replay.issue_spec
  refine ⟨A+B+1,?_⟩
  intro J h p x y u v r j ok left right small
  obtain ⟨e,f⟩ := a ok u v r j
  obtain ⟨g,k⟩ := b ok.exact.2.1 (ready (j := j) left right ok small)
  have pos : 0 < Replay.access p.1.1 := Nat.succ_pos _
  simp only [broadcast,Fixed.pass,Cost.bind,send,e]
  refine ⟨Reply.of_sent ok left right g,?_⟩
  rw [Nat.add_mul,Nat.add_mul]
  omega

end GMP.Near.Pivots
