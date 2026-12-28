import GMP.Near.Tiny.Gate

/-!
# Picking a surviving occurrence
-/

namespace GMP.Near.Tiny

open GMP.Near.Micro GMP.Cost GMP.Queries.Digit GMP.Near.Fixed

abbrev Probe := Shape × Packet
abbrev Hit := ℕ × ℕ
abbrev Attempt := Probe × ℕ × Hit

def size (x : Probe) := radix x.1
def task (x : Probe) (i : ℕ) : Task := (x.1,x.2,i)

def attempt (x : Probe) (i : ℕ) (h : Hit) :=
  if accepts (task x i) then (i+1,shade (task x i)) else h

def find (x : Probe) := sweep (attempt x) (0,0) x.1.1

def attemptCode : Code (extended size) (fun z : Attempt => attempt z.1 z.2.1 z.2.2) := by
  let p : Code (extended size) (fun z : Attempt => task z.1 z.2.1) :=
    Code.fixed _ (by fixed_formula)
  let q := p.thenRun (acceptCode.both shadeCode) (Poly.param _)
  unfold attempt
  exact q.after (g := fun y =>
    if y.2.1 then (y.1.2.1+1,y.2.2) else y.1.2.2) (by fixed_formula)

def findCode : Code size find := by
  let n : Code size (fun x => x.1.1) := Code.fixed _ (by fixed_formula)
  let start : Code size (fun _ => ((0,0) : Hit)) := Code.fixed _ (by fixed_formula)
  exact n.indexed (rowPoly.change Prod.fst (fun _ => le_rfl)) start attemptCode

def Found (x : Probe) (n : ℕ) (h : Hit) :=
  (h.1 = 0 ∧ ∀ i < n, accepts (task x i) ≠ true) ∨
    ∃ i < n, h = (i+1,shade (task x i)) ∧ accepts (task x i) = true

theorem find_spec (x : Probe) : Found x x.1.1 (find x) := by
  apply sweep_spec (Found x)
  · exact Or.inl ⟨rfl,fun _ hi => False.elim ((Nat.not_lt_zero _) hi)⟩
  intro i _ a ha
  unfold attempt
  split
  next ok => exact Or.inr ⟨i,Nat.lt_succ_self i,rfl,ok⟩
  next bad =>
    rcases ha with ⟨e,old⟩|⟨j,hj,eq,acc⟩
    · refine Or.inl ⟨e,?_⟩
      intro j lt
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with h|h
      · subst j; exact bad
      exact old j h
    exact Or.inr ⟨j,Nat.lt_succ_of_lt hj,eq,acc⟩

end GMP.Near.Tiny
