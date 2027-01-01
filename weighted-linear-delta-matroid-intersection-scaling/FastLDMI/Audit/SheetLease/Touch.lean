import FastLDMI.Audit.SheetLease.Sparse
import FastLDMI.Audit.PrivateBatch.Log

/-! # Interleaving captures and writes with the observed time-monad events -/

open Matrix Finset LDMI
namespace FastLDMI.Audit.SheetLease
open Arbor Unroll Shear Mutation Steps
noncomputable section

set_option maxHeartbeats 46000
variable {V W K : Type} [DecidableEq V] [Field K]


inductive Touch (V W K : Type)
  | retain (i : V) (r : W → K)
  | publish (p : V × (W → K))

abbrev Shelf (V W K : Type) := History V (W → K)

inductive Safe : Shelf V W K → List (Touch V W K) → Shelf V W K → Prop
  | nil (H) : Safe H [] H
  | hold {H : Shelf V W K} {i : V} {r : W → K} {l Q} (e : H.row (H.head i) = some r) (tail : Safe H l Q) :
      Safe H (.retain i r :: l) Q
  | store {H : Shelf V W K} {p : V × (W → K)} {l Q} (tail : Safe (H.install p.1 p.2) l Q) :
      Safe H (.publish p :: l) Q

namespace Safe
variable {H P Q : Shelf V W K} {l r : List (Touch V W K)}

omit [Field K] in
theorem link (a : Safe H l P) (b : Safe P r Q) : Safe H (l ++ r) Q := by
  induction a with
  | nil => exact b
  | hold e _ ih => exact .hold e (ih b)
  | store _ ih => exact .store (ih b)

omit [Field K] in
theorem stable (a : Safe H l P) : H.Preserves P := by
  induction a with
  | nil => exact fun ⦃_ _⦄ h => h
  | hold _ _ ih => exact ih
  | store _ ih => exact (History.preserved _ _ _).trans ih

omit [Field K] in
theorem writes (H : Shelf V W K) (u : Edits V W K) :
    Safe H (u.map Touch.publish) (H.follow u) := by
  induction u generalizing H with
  | nil => exact .nil _
  | cons p u ih => exact .store (ih _)

omit [Field K] in
/-- At any capture both the row in scope and its value at the end of the
recursion are determined by the same handle. -/
theorem pinned {i : V} {g : W → K} (a : Safe H (l ++ .retain i g :: r) Q) :
    ∃ P, Safe H l P ∧ P.row (P.head i) = some g ∧ Q.row (P.head i) = some g := by
  induction l generalizing H with
  | nil =>
    cases a with
    | hold e t => exact ⟨_,.nil _,e,t.stable e⟩
  | cons x l ih =>
    cases a with
    | hold e t =>
      obtain ⟨P,b,u,d⟩ := ih t
      exact ⟨P,.hold e b,u,d⟩
    | store t =>
      obtain ⟨P,b,u,d⟩ := ih t
      exact ⟨P,.store b,u,d⟩

end Safe

open PrivateBatch Subcalls

variable {O A B : Type}

abbrev Line (V W K A : Type) := PrivateBatch.Book (Touch V W K) A

def choose (g : Bool) (p q : Unit → PrivateBatch.Book O A) : PrivateBatch.Book O A :=
  let r := if g then p () else q ()
  ⟨r.val,units [.load,.branch] ++ r.tape,r.calls⟩

theorem choose_correct {δ : O → ℕ} (g : Bool)
    {p q : Unit → PrivateBatch.Book O A} {u v : Unit → Pulse A}
    (x : Correct δ (p ()) (u ())) (y : Correct δ (q ()) (v ())) :
    Correct δ (choose g p q) (Pulse.test g u v) := by
  cases g
  · refine ⟨y.1,?_⟩
    change elapsed (units [.load,.branch] ++ (q ()).tape) + _ = 2 + (v ()).time
    rw [append,count_units,Nat.add_assoc]
    exact congrArg (2 + ·) y.2
  · refine ⟨x.1,?_⟩
    change elapsed (units [.load,.branch] ++ (p ()).tape) + _ = 2 + (u ()).time
    rw [append,count_units,Nat.add_assoc]
    exact congrArg (2 + ·) x.2

abbrev Same (x : PrivateBatch.Book O A) (y : Pulse A) := Correct (fun _ => 0) x y

theorem exact_time {x : PrivateBatch.Book O A} {y : Pulse A} (e : Same x y) :
    elapsed x.tape = y.time := by
  simpa [saved] using e.2

/-- A captured pointer is charged at the ordinary cost of `Pulse.read`. -/
def read (A : Matrix V W K) (h : V) : Line V W K (W → K) :=
  let x := A h
  ⟨x,units [.load,.load,.fetch],[.retain h x]⟩

omit [Field K] [DecidableEq V] in
theorem read_ok (A : Matrix V W K) (h : V) :
    Same (read A h) (Pulse.read A h) := ⟨rfl,rfl⟩

def alternate (v : Axis V) (A : Matrix V V K) (h : V) (d : V → K) :
    Line V W K (Matrix V V K) :=
  let u := replace v A h d
  ⟨u.value,units u.events,[]⟩

theorem alternate_ok (v : Axis V) (A : Matrix V V K) (h : V) (d : V → K) :
    Same (alternate (W:=W) v A h d) (Shear.replace v A h d) := by
  obtain ⟨a,b,_⟩ := replaces v A h d
  exact ⟨a,(Nat.add_zero _).trans ((count_units _).trans b)⟩

variable [DecidableEq K]
def modify (w : Axis W) (l : List V) (h : V) (f : V → K) (A : Matrix V W K) :
    Line V W K (Matrix V W K) :=
  let u := sparse w l h f A
  ⟨u.value,units u.events,.retain h (A h) :: u.writes.map Touch.publish⟩

theorem modify_ok (w : Axis W) (l : List V) (h : V) (f : V → K) (A : Matrix V W K) :
    Same (modify w l h f A) (Shear.sparse w l h f A) := by
  obtain ⟨a,b,_⟩ := sparse_correct w l h f A
  refine ⟨a,?_⟩
  simp only [modify,count_units,b]
  simp [saved,Function.comp_def]


end
end FastLDMI.Audit.SheetLease
