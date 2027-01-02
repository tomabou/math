import NR15.Root.Sides

/-! Heavy-path decomposition with sparse bilateral adjacency. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Spine
open NR53 NR15.Run Finset RangeCheck Chain
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ} {χ : I → Bool}
  {a n b : ℕ} {i j : I} {S T : Finset I}
  {U : Bool → Finset ℕ} {k : Bool → ℕ} {r : Bool → Index}
  {d : Many.Sides Bank} {x : Surface F} {δ : I → Finset I}
  {h : I → I} {o : Mem ℕ}


abbrev Info (F : Type) := (Request F × (Stack × Stack)) × Stack
abbrev Deal := Many.Sides Bank × ℕ × Stack × Stack
def others (s : Stack) (o : Mem ℕ) :=
  picked s fun j => decide (o j ≠ o (s.2 0))
def info (v : Plan F) (y : Output) : Info F :=
  (((v.1.1,y.1),divide (listAll v.1.1) (loose v.1.1 v.1.2 y.2)),
    others (listAll v.1.1) v.1.2)
def ok (u : Info F) := decide (0 < u.1.2.1.1) || decide (u.2.1 = 0)
def lightDeal (u : Info F) : Deal :=
  if 0 < u.1.2.1.1 then (u.1.1.2,0,u.1.2) else (u.1.1.2,2,listAll u.1.1.1,Stack.zero)
def Fast : Row (Info F) Deal := fun u z t => z = lightDeal u ∧ 1 ≤ t
def Heavy : Row (Info F) Deal := fun u z t =>
  1 ≤ t ∧ ((listAll u.1.1.1).1 : ℝ) ≤ t ∧
  ∃ y b, Balanced u.1.1 y b ∧ b ≤ t ∧
    z = (y.1,1,shorter (divide (listAll u.1.1.1) y.2))
def Branch : Row (Info F) Deal := Engine.Fork ok Fast Heavy
def Decide : Row (Plan F) Deal := fun v z t =>
  1 ≤ t ∧ ((listAll v.1.1).1:ℝ) ≤ t ∧
  ∃ y b, CheckAll v y b ∧ b ≤ t ∧ Branch (info v y) z t

theorem pay_heavy : Bill F (Heavy (F:=F)) := by
  apply Bill.uniform
  intro J a b T g
  have t : Budget T := fun i => (g i).1
  choose y B h m e using fun i => (g i).2.2
  have d := ((show Fixed F (fun u : Info F => u.1.1) by circuit).paid a t).seq
    ((pay_balanced.paid (b:=y) h).mono m)
  let s := fun z : Info F × Output => listAll z.1.1.1.1
  let p := fun z : (Info F × Output) × ℕ => z.1.2.2 z.2
  have q := (Paid.input.pair d).seq
    (pay_divide (show Fixed F s by unfold s; circuit)
      (show Fixed F p by unfold p; circuit) t fun i => (g i).2.1)
  exact ((d.fst.pair q).thenFixed
    (show Fixed F (fun u : Many.Sides Bank × Stack × Stack => ((u.1,1,shorter u.2) : Deal))
      by circuit) t).congr fun i => (e i).symm

theorem pay_decide : Bill F (Decide (F:=F)) := by
  have h : Bill F (Branch (F:=F)) :=
    Engine.fork (by circuit) (Bill.fit lightDeal (by circuit) fun p => ⟨p.1.symm,p.2⟩) pay_heavy
  apply Bill.uniform
  intro J a b T g
  have t : Budget T := fun i => (g i).1
  choose y B w m e using fun i => (g i).2.2
  have d := (pay_all.paid (b:=y) w).mono m
  let s := fun z : Plan F × Output => listAll z.1.1.1
  let p := fun z : (Plan F × Output) × ℕ => loose z.1.1.1.1 z.1.1.1.2 z.1.2.2 z.2
  have q := (Paid.input.pair d).seq
    (pay_divide (show Fixed F s by unfold s; circuit)
      (show Fixed F p by unfold p; circuit) t fun i => (g i).2.1)
  let u := fun z : Plan F × ℕ =>
    decide (z.1.1.2 z.2 ≠ z.1.1.2 ((listAll z.1.1.1).2 0))
  have v := Stack.paid_take a
    (show Fixed F (fun z : Plan F => listAll z.1.1) by circuit)
    (show Fixed F u by unfold u; circuit) t (fun i => (g i).2.1)
  exact (((((Paid.input (a:=a)).fst.fst.pair d.fst).pair q).pair v)).seq (h.paid e)

end NR15.Root.DNS.Spine

