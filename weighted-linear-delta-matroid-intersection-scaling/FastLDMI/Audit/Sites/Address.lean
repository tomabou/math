import FastLDMI.Audit.Sites.Member
import FastLDMI.Audit.Sites.Global

/-!
The global Gale output is queried both by sparse callbacks and by
three-step dense bit reads. Since Gale already visits every address,
write the ambient length as a sentinel for an unselected address.
All selected stamps are smaller than the cached output length.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Sparse
variable {z : Buffer V} {e : Entries V} {x : V}

def absent (e : Entries V) (n : ℕ) (i : V) : Entries V :=
  ⟨⟨Function.update e.table.stamp i n,e.table.back⟩,e.rows,e.len⟩

theorem Indexed.absent (a : Indexed e) (v : e.len ≤ n) (p : x ∉ e.rows) :
    Indexed (Sites.absent e n x) := by
  refine ⟨a.1,fun i => ?_⟩
  rw [Sparse.hit_iff]
  by_cases b : i = x
  · subst i
    simp [Sites.absent,p,Nat.not_lt.mpr v]
  simp only [Sites.absent,Function.update_of_ne b]
  exact (Sparse.hit_iff e i).symm.trans (a.2 i)

def writeIndex (z : Buffer V) (n : ℕ) (p : V → Measured Bool) :
    List V → Measured (Entries V)
  | [] => ⟨blank z,steps [.read,.jump,.write]⟩
  | i::l =>
    let b := p i
    let y := writeIndex z n p l
    ⟨if b.result then Sparse.push y.result i else absent y.result n i,
      b.time+y.time+steps [.read,.jump,.read,.read,.jump,.read,.jump,.read,.write,
        .read,.jump,.read,.write,.write,.add,.write]⟩

def Direct (e : Entries V) := Indexed e ∧ ∀ i, e.table.stamp i < e.len ↔ i ∈ e.rows

theorem index_pass (z : Buffer V) (n : ℕ) (p : V → Measured Bool) (l : List V)
    (v : l.length ≤ n) :
    let q := writeIndex z n p l
    let w := Gale.write p l
    Indexed q.result ∧ q.result.rows = w.result ∧ q.time = w.time ∧
      ∀ i ∈ l, i ∉ q.result.rows → q.result.table.stamp i = n := by
  induction l with
  | nil => simp [writeIndex,Gale.write,Indexed,blank,Sparse.hit_iff,valid]
  | cons x l ih =>
    obtain ⟨a,b,t,g⟩ := ih (by simp only [List.length_cons] at v;omega)
    have w : (writeIndex z n p l).result.len ≤ n := by
      rw [a.1.1,b,Gale.write_val]
      exact (List.length_filter_le _ _).trans (by simp only [List.length_cons] at v;omega)
    cases c : (p x).result <;>
      simp only [writeIndex,Gale.write,c,if_true,if_false,Bool.false_eq_true,t]
    · have h : x ∉ (writeIndex z n p l).result.rows := by rw [b,Gale.write_val];simp [c]
      refine ⟨a.absent w h,b,trivial,fun i e j => ?_⟩
      by_cases f : i = x
      · simp [absent,f]
      simp only [absent,Function.update_of_ne f]
      exact g i ((List.mem_cons.mp e).resolve_left f) j
    refine ⟨a.push _,congrArg (List.cons x) b,trivial,fun i e j => ?_⟩
    simp only [Sparse.push,List.mem_cons,not_or] at j
    simp only [Sparse.push,Function.update_of_ne j.1]
    exact g i ((List.mem_cons.mp e).resolve_left j.1) j.2

theorem writeIndex_exact (z : Buffer V) (d : Axis V) (p : V → Measured Bool) :
    let q := writeIndex z d.len p d.indices
    let w := Gale.write p d.indices
    Direct q.result ∧ q.result.rows = w.result ∧ q.time = w.time := by
  obtain ⟨a,b,c,g⟩ := index_pass z d.len p d.indices le_rfl
  refine ⟨⟨a,?_⟩,b,c⟩
  intro i
  constructor
  · intro y
    by_contra e
    have r : (writeIndex z d.len p d.indices).result.len ≤ d.len := by
      rw [a.1.1,b,Gale.write_val]
      exact List.length_filter_le _ _
    rw [g i (d.contains _) e] at y
    exact Nat.not_lt.mpr r y
  intro e
  exact ((Sparse.hit_iff _ _).mp ((a.2 i).mpr e)).1

end FastLDMI.Audit.Sites
