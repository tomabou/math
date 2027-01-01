import FastLDMI.Audit.Sites.Descriptor
import FastLDMI.Arms.TF.Assemble

/-!
The decomposition of a survey as `L ++ [X]` in the execution rule
amounts to a traversal with one lookahead pointer. Two more traversals
concatenate the three output segments. The billed length formulas are
exactly the times of those procedures.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

variable {A : Type}

def look (x : A) : List A → Measured (List A × A)
  | [] => ⟨([],x),steps [.read,.jump,.write,.write]⟩
  | y :: ys =>
    let b := look y ys
    ⟨(x::b.result.1,b.result.2),b.time+
      steps [.read,.jump,.read,.read,.jump,.read,.read,.write,.write,.write]⟩

theorem look_exact (x : A) (l : List A) :
    let w := look x l
    x::l = w.result.1 ++ [w.result.2] ∧ w.time = 4+10*l.length := by
  induction l generalizing x with
  | nil => exact ⟨rfl,rfl⟩
  | cons i l ih =>
    obtain ⟨p,t⟩ := ih i
    simp only [look,List.cons_append,t,List.length_cons,steps,List.length_nil]
    exact ⟨congrArg (x::·) p,by omega⟩

def peel : List A → Measured (Option (List A × A))
  | [] => ⟨none,steps [.read,.jump,.write]⟩
  | x::l =>
    let w := look x l
    ⟨some w.result,w.time+steps [.read,.jump,.read,.read,.write]⟩

theorem peel_iff {x : A} {l r : List A} : (peel l).result = some (r,x) ↔ l = r ++ [x] := by
  cases l with
  | nil => simp [peel]
  | cons y l =>
    have p := (look_exact y l).1
    change some (look y l).result = some (r,x) ↔ _
    conv => rhs; lhs; rw [p]
    simp [List.append_singleton_inj,Prod.ext_iff]

theorem peel_time (x : A) (r : List A) :
    (peel (r++[x])).time = TF.emitCost (r++[x])+TF.emitCost r := by
  generalize e : r++[x] = l
  cases l with
  | nil => simp at e
  | cons y l =>
    have t := congrArg List.length e
    simp only [List.length_append,List.length_cons,List.length_nil] at t
    simp only [peel,(look_exact _ _).2,TF.emitCost_eq,List.length_cons,steps,List.length_nil]
    omega

def copy (tail : List A) : List A → Measured (List A)
  | [] => ⟨tail,steps [.read,.jump]⟩
  | x::l =>
    let p := copy tail l
    ⟨x::p.result,p.time+steps [.read,.jump,.read,.write,.write]⟩

theorem copy_exact (tail l : List A) :
    copy tail l = ⟨l++tail,TF.emitCost l⟩ := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [copy,ih]
    simp [TF.emitCost,steps,Nat.add_comm]

def concat (L P N : List A) : Measured (List A) :=
  let q := copy N P
  let t := copy q.result L
  ⟨t.result,t.time+q.time⟩

theorem concat_exact (L P N : List A) :
    concat L P N = ⟨L++P++N,TF.emitCost L+TF.emitCost P⟩ := by
  simp [concat,copy_exact]

theorem charge_map {Z : Type} (f : A → Z) (l : List A) :
    TF.emitCost (l.map f) = TF.emitCost l := by simp [TF.emitCost_eq]

end FastLDMI.Audit.Sites
