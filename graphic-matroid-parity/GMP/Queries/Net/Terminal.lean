import GMP.Queries.Keys.Dynamic
import GMP.Queries.Keys.Walk

/-!
# A searchable last level of the reduction

Each final walk has a physical slot. The registry remembers its
occurrences and the search index points to the same slot. All
identifiers, including the two end names, remain separate cells.
-/

namespace GMP.Queries.Net

open GMP.Cost GMP.Structures GMP.Structures.Mutations
open Digit.Dynamic

abbrev Terminal (A : Type) := Registry A × Keys.Index.State

variable {A Y R : Type} {T : Keys.Test A Y} {M N F j h : ℕ}
  {s : Terminal A} {v : Multiset (Row A)} {f : A → List R} {rate : ℕ → ℕ}

def viewTest (T : Keys.Test A Y) := T.reindex (fun x : ℕ × ℕ × A => x.2.2) id

theorem view_small (u : T.Small) (a : Scalar Keys.Bit A) (b : Scalar Keys.Bit Y) :
    (viewTest T).Small := u.reindex a b (.snd (.snd .arg)) .arg

def indexed (T : Keys.Test A Y) (M h : ℕ) (s : Terminal A)
    (v : Multiset (Row A)) :=
  Index M s.1 v ∧ Keys.Index.Stored (viewTest T) M h s.2 v

def make (T : Keys.Test A Y) (b : A) (x : ℕ × ℕ) : Run (Terminal A) :=
  Cost.bind (initial b x.1) fun a =>
  frame (Keys.Index.build (viewTest T)) (a,x)

def updateUsing {S : Type} (p : Action A S) : Action A (Registry A × S) :=
  fun z =>
  Cost.bind (frame record ((z.1.2,z.2),z.1.1,z.2)) fun a =>
  frame p (a.2,a.1)

def getUsing {S : Type} (q : S × Y → Run (S × Maybe ℕ)) (b : A)
    (x : (Registry A × S) × Y) : Run ((Registry A × S) × Maybe A) :=
  Cost.bind (frame q (x.1.1,x.1.2,x.2)) fun z =>
  Cost.bind (Cost.read z.1 z.2.2.2 (false,0,0,0,b)) fun w =>
  ret ((z.1,z.2.1),z.2.2.1,w.2.2.2.2)

def update (T : Keys.Test A Y) : Action A (Terminal A) :=
  updateUsing (Keys.Index.change (viewTest T))

def getWalk (T : Keys.Test A Y) : A → Terminal A × Y → Run (Terminal A × Maybe A) :=
  getUsing (Keys.Index.query (viewTest T))

theorem updateUsing_checked {S : Type} {p : Action A S} (a : Scalar Keys.Bit A)
    (hp : Checked Keys.Bit p) : Checked Keys.Bit (updateUsing p) := by
  certify_cost [record_checked a]

theorem getUsing_checked {S : Type} {q : S × Y → Run (S × Maybe ℕ)} (a : Scalar Keys.Bit A)
    (b : A) (hq : Checked Keys.Bit q) : Checked Keys.Bit (getUsing q b) := by
  certify_cost

variable (v₀ : Keys.Index.Works (viewTest T) rate)
include v₀

theorem make_checked (a : Scalar Keys.Bit A) (b : A) :
    Checked Keys.Bit (make T b) := by certify_cost [initial_checked a b,v₀.checkedBuild]

theorem update_checked (a : Scalar Keys.Bit A) :
    Checked Keys.Bit (update T) := updateUsing_checked a v₀.checkedChange

theorem get_checked (a : Scalar Keys.Bit A) (b : A) :
    Checked Keys.Bit (getWalk T b) := getUsing_checked a b v₀.checkedQuery

theorem make_spec (b : A) (M h : ℕ) :
    let z := make T b (M,h)
    indexed T M h z.1 0 ∧ z.2 ≤ (M+1)*(rate h+3) := by
  have q := v₀.initial M h
  refine ⟨⟨initial_index _ _,q.1⟩,?_⟩
  change 1+3*M+(Keys.Index.build (viewTest T) (M,h)).2+1 ≤ _
  rw [Nat.mul_add,Nat.mul_comm (M+1) 3]
  omega

omit v₀ in
theorem smaller (k : Legal M F j N f v) : Keys.Index.Legal M v :=
  ⟨k.distinct,fun x hx => (k.good x hx).1⟩

theorem update_spec (M F j N h : ℕ) (f : A → List R) :
    Supports (update T) (Legal M F j N f) (indexed T M h) (rate h+2) := by
  refine ⟨fun e a => a.shrink e,?_⟩
  intro s x y c a u b t
  have p := record_spec.change a.1 u b t
  have q := (v₀.mutate M h).change a.2 (smaller u) (smaller b) t
  exact ⟨⟨p.1,q.1⟩,by simp only [update,updateUsing,frame,Cost.bind]; omega⟩

end GMP.Queries.Net
