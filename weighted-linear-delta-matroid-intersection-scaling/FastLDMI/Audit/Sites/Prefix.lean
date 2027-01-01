import FastLDMI.Audit.Sites.Counter

/-!
The start and physical coordinates have one tagged address space.
Each entry stores two mask bits, its key, its current representative
and a symbolic reference to the already assembled board. The row field
of the symbol is a reference. Its cells are read during the charged
activity scan and subsequent kernels.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TJ Arms.TJ.Lane
noncomputable section
variable {A I : Type} [LinearOrder A] [LinearOrder I]

structure Stamp (A I K : Type) where
  mask : Bool
  whole : Bool
  key : ℕ
  representative : Idx A I
  symbol : Symbol (Idx A I) K

def marked (a : Finset I) (x : Idx A I) : Bool :=
  Sum.elim (fun _ => false) (fun i => decide (i ∈ a)) (ofLex x)

theorem marked_iff [Fintype A] [Fintype I] (a : Finset I) (x : Idx A I) :
    marked a x = true ↔ x ∈ Lane.push A a := by
  induction x using Lane.cases with
  | u j => simp [marked,src]
  | v i =>
    rw [Lane.pos_push]
    exact decide_eq_true_iff

def initStamp (o : Order (Idx A I)) (C : Board (Idx A I) K) (p : A) (a : Finset I)
    (x : Idx A I) : Stamp A I K :=
  ⟨marked a x,true,o.key x,TJ.Queue.unify p x,⟨C.1 x,.read x,C.2 x⟩⟩

def assignPrefix (o : Order (Idx A I)) (C : Board (Idx A I) K)
    (p : A) (a : Finset I) (old : Idx A I → Stamp A I K) :
    List (Idx A I) → Measured (Idx A I → Stamp A I K)
  | [] => ⟨old,steps [.read,.jump]⟩
  | i::l =>
    let w := assignPrefix o C p a old l
    let u := initStamp o C p a i
    ⟨Function.update w.result i u,w.time+steps [
      .read,.read,.jump,.write,.write,.read,.read,.jump,.write,.write,
      .read,.read,.add,.write,.write,.read,.read,.jump,.write,.write,
      .read,.read,.jump,.write,.write,.read,.read,.jump,.write]⟩

omit [Field K] in
theorem assignPrefix_exact (o : Order (Idx A I)) (C : Board (Idx A I) K) (p : A)
    (a : Finset I) (old : Idx A I → Stamp A I K) (l : List (Idx A I)) :
    let w := assignPrefix o C p a old l
    (∀ i ∈ l, w.result i = initStamp o C p a i) ∧ w.time = 2+l.length*29 := by
  induction l with
  | nil => exact ⟨by simp,rfl⟩
  | cons x l ih =>
    obtain ⟨v,t⟩ := ih
    simp only [assignPrefix,List.length_cons,t,steps,List.length_nil]
    refine ⟨fun i h => ?_,by omega⟩
    by_cases b : i = x
    · subst i;exact Function.update_self _ _ _
    exact (Function.update_of_ne b _ _).trans (v _ ((List.mem_cons.mp h).resolve_left b))

def tagPairs (A : Type) : List (I × I) → Measured (List (Idx A I × Idx A I))
  | [] => ⟨[],steps [.read,.jump]⟩
  | (i,j)::l =>
    let y := tagPairs A l
    ⟨(pos i,pos j)::y.result,y.time+steps [
      .read,.read,.jump,.read,.read,.jump,.write,.write,.read,.read,
      .jump,.write,.write]⟩

omit [LinearOrder I] in
theorem tagPairs_exact (A : Type) (l : List (I × I)) :
    tagPairs A l = ⟨Lane.tags A l,2+l.length*13⟩ := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨i,j⟩ := x
    rw [tagPairs,ih]
    simp [Lane.tags,steps,Nat.add_mul,Nat.add_assoc]

end
end FastLDMI.Audit.Sites
