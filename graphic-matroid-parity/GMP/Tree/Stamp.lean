import GMP.Tree.Traverse

/-!
# Filling the unselected input rows

The vertex array supplies both endpoint ranks in two scalar reads.
This last scan never overwrites a root or selected interval.
-/

namespace GMP.Tree

open Finset GMP.Cost GMP.Reduction.ArrayCode

def endpoints (b : Outer.Board) (a : Array Node) (i : ℕ) :=
  Cost.bind (Cost.mul 2 i) fun j =>
  Cost.bind (edgeAt b.1.2 j) fun e =>
  Cost.bind (Cost.read a e.1 (unseen b.1.1)) fun x =>
  Cost.bind (Cost.read a e.2 (unseen b.1.1)) fun y =>
  Cost.bind (Cost.add i 1) fun name =>
  ret (name,false,x.1,y.1)

def stamp (b : Outer.Board) (a : Array Node) (i : ℕ) (z : Array Row) :=
  branch (picked b i) (fun _ => ret z) (fun _ =>
    Cost.bind (endpoints b a i) fun p => Cost.write z p.1 p.2)

abbrev WriteEnv := (Outer.Board × Array Node) × ℕ

section Syntax

variable {F : Type} [Field F] [DecidableEq F]

theorem checkedStamp : Checked F (fun z : ℕ × WriteEnv × Array Row =>
    keep z.2.1 (stamp z.2.1.1.1 z.2.1.1.2 z.1 z.2.2)) := by
  unfold stamp
  apply branchKeep
  · certify_cost
  · exact .value .snd
  apply letKeep
  · certify_cost
  exact .update (.pair .bit (.pair .index .index)) (.comp .fst .snd)
    (.fst (.snd .arg)) (.snd (.snd .arg))

theorem checkedFinish : Checked F (fun z : WriteEnv × Array Row =>
    keep z.1.1.1 (loop z.1.2 (stamp z.1.1.1 z.1.1.2) z.2)) := by
  have p := checkedLoop (E := WriteEnv) (S := Array Row) (n := Prod.snd)
    (body := fun i w => stamp w.1.1 w.1.2 i) (.snd .arg) (checkedStamp (F := F))
  exact .output p (.split (.comp .fst .fst) .arg)

end Syntax

variable {n m : ℕ} {G : Instance (Fin n) (Fin m)} {s : Finset (Fin m)}
  {w : Stage n m} {a : Machine} {z : Array Row} {i : ℕ}

def otherRow (G : Instance (Fin n) (Fin m)) (w : Stage n m) (e : Edge m) : Row :=
  (false,w.t.rank (G.edge e).1,w.t.rank (G.edge e).2)

structure Marked (G : Instance (Fin n) (Fin m)) (s : Finset (Fin m)) (w : Stage n m)
    (old : Array Row) (i : ℕ) (z : Array Row) : Prop where
  size : z.size = capacity n m
  other : ∀ e ∉ Instance.positions s, slot e < i → row z (inputId e) = otherRow G w e
  kept : ∀ j, (∀ e ∉ Instance.positions s, slot e < i → inputId e ≠ j) → row z j = row old j

theorem endpoints_eq (h : Finished G (Instance.positions s) w a) (e : Edge m) :
    endpoints (board G s) a.nodes (slot e) = ((inputId e,otherRow G w e),15) := by
  have node1 := (h.stored.known (G.edge e).1 (h.all _).1).1
  have node2 := (h.stored.known (G.edge e).2 (h.all _).1).1
  simp only [node] at node1 node2
  have nsize : (board G s).1.1 = n := rfl
  simp only [endpoints,Cost.bind,Cost.mul,slot_read,edgeIndex,nsize,Cost.read,node1,node2,
    Cost.add,slot_eq,ret,otherRow]

theorem stamp_spec (h : Finished G (Instance.positions s) w a) (i) (hi : i < 2*m)
    (z : Array Row) (p : Marked G s w a.rows i z) :
    Marked G s w a.rows (i+1) (stamp (board G s) a.nodes i z).1 ∧
    (stamp (board G s) a.nodes i z).2 ≤ 21 := by
  obtain ⟨e,rfl⟩ := at_slot hi
  rw [stamp,picked_eq]
  by_cases mem : e ∈ Instance.positions s
  · simp only [branch,decide_eq_true mem,ite_true,ret]
    refine ⟨⟨p.size,?_,?_⟩,by decide⟩
    · intro f hf lt
      have ne : slot f ≠ slot e := fun eq => hf ((slot_injective eq).symm ▸ mem)
      exact p.other f hf (by omega)
    exact fun j keep => p.kept j (fun f hf lt => keep f hf (by omega))
  simp only [branch,decide_eq_false mem,Bool.false_eq_true,ite_false,Cost.bind,
    endpoints_eq h,Cost.write]
  have valid : inputId e < z.size := by
    rw [p.size,capacity]
    have := inputId_bounds e
    omega
  refine ⟨⟨Array.size_setIfInBounds.trans p.size,?_,?_⟩,by decide⟩
  · intro f hf lt
    rw [row_write _ _ _ _ valid]
    by_cases eq : inputId e = inputId f
    · rw [ite_eq_left eq,inputId_injective eq]
    rw [ite_eq_right eq]
    have ne : slot f ≠ slot e := fun q => eq (congrArg inputId (slot_injective q).symm)
    exact p.other f hf (by omega)
  · intro j keep
    rw [row_write _ _ _ _ valid,ite_eq_right (keep _ mem (by omega))]
    exact p.kept j (fun f hf lt => keep f hf (by omega))

theorem finish_spec (h : Finished G (Instance.positions s) w a) :
    let z := loop (2*m) (stamp (board G s) a.nodes) a.rows
    Marked G s w a.rows (2*m) z.1 ∧ z.2 ≤ 1+46*m := by
  have init : Marked G s w a.rows 0 a.rows := ⟨h.written.size,by simp,by simp⟩
  obtain ⟨ok,cost⟩ := loop_bound (Marked G s w a.rows) init (stamp_spec h)
  exact ⟨ok,by omega⟩

end GMP.Tree
