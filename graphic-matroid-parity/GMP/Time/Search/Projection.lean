import GMP.Time.Search.Names
import GMP.Shell.Tape

/-!
# The GF(2) path projection

A projection counts one designated endpoint per original pair. It is
stable under splice and linear under concatenation. A new upper label
therefore needs only three earlier path references, including the
projection to its old parent. On a hit the disjoint paths include both
ends of each selected line, so this is the actual returned exchange.
-/

namespace GMP.Search.Routes

open UMP UMP.HI UMP.HI.Reverse Ordered.Input GMP.Shell
open scoped symmDiff

variable {n m : ℕ} {x y z : Node n m} {p q a b : List (Node n m)}

def mark : Node n m → UMP.Selection m
  | .inl (i,false) => {i}
  | _ => ∅

def project : List (Node n m) → UMP.Selection m
  | [] => ∅
  | x::p => mark x ∆ project p

@[simp] theorem mark_mem (i : Fin m) (x : Node n m) : i ∈ mark x ↔ x = .inl (i,false) := by
  rcases x with ⟨j,b⟩|x
  · cases b <;> simp [mark,eq_comm]
  simp [mark]

@[simp] theorem empty_left (s : UMP.Selection m) : (∅ : UMP.Selection m) ∆ s = s :=
  bot_symmDiff _

@[simp] theorem empty_right (s : UMP.Selection m) : s ∆ (∅ : UMP.Selection m) = s :=
  symmDiff_bot _

@[simp] theorem project_append (p q : List (Node n m)) :
    project (p ++ q) = project p ∆ project q := by
  induction p with
  | nil => simp [project]
  | cons x p ih => simp only [List.cons_append,project,ih,symmDiff_assoc]

@[simp] theorem project_reverse (p : List (Node n m)) :
    project p.reverse = project p := by
  induction p with
  | nil => rfl
  | cons x p ih => simp [project,ih,symmDiff_comm]

theorem project_mem (nd : p.Nodup) (i : Fin m) :
    i ∈ project p ↔ Sum.inl (i,false) ∈ p := by
  induction p with
  | nil => simp [project]
  | cons x p ih =>
    obtain ⟨miss,h⟩ := List.nodup_cons.mp nd
    rw [project,Finset.mem_symmDiff,mark_mem,ih h,List.mem_cons]
    grind

theorem project_upper (h : z ∉ a) :
    project (Path.upper q (a ++ z :: b) z) =
      (project (a ++ z :: b) ∆ project q) ∆ project a := by
  rw [Path.upper_eq h,Path.turn]
  simp only [project_append,project_reverse,project,empty_right]
  rw [symmDiff_right_comm (project a ∆ _) _ (project a),symmDiff_symmDiff_self']
  ac_rfl

theorem project_suffix (h : z ∉ a) :
    project (suffix (a ++ z :: b) z) ∆ mark z = project (a ++ z :: b) ∆ project a := by
  rw [suffix_split h,project_append,project,symmDiff_symmDiff_self',symmDiff_comm]

variable {F : Type} [Field F] [DecidableEq F] {A : PairMatrix F n m}
  {s : UMP.Selection m} {t : State (Node n m) F} {k j : ℕ}

theorem hit_projection (hs : Independent A s)
    (hit : (execute A s (2*m+n) k).1 = .hit t j x y) :
    s ∆ (project (t.path x) ∆ project (t.path y)) = Reverse.project s t x y := by
  obtain ⟨nd,_,bal⟩ := hit_paths hs (Nat.le_add_right _ _) hit
  rw [← project_append,Reverse.project]
  congr 1
  ext i
  exact (project_mem nd i).trans ((paired_of_balance nd bal).names i false).symm

omit [DecidableEq F] in
theorem project_aux (i : Fin (2*m+n+1)) (b : Bool) :
    mark (n := n) (m := m) (.inr (.inr (i,b))) = ∅ := rfl

theorem project_reserve (A : PairMatrix F n m) (s : UMP.Selection m) (i : ℕ) (b : Bool) :
    mark ((config A s).reserve i b) = ∅ := rfl

theorem project_make (A : PairMatrix F n m) (s : UMP.Selection m)
    (t : State (Node n m) F) (u g : Node n m) (inside : Node n m → Bool) :
    let d := (config A s).make t u g inside
    project [d.bud,d.tip] = ∅ := by
  simp [Config.make,project,project_reserve]

theorem project_pair (A : PairMatrix F n m) (s : UMP.Selection m)
    (i : Fin m) (b : Bool) :
    project [Sum.inl (i,b),(config A s).mate (.inl (i,b))] = {i} := by
  cases b <;> simp [config,setup,project,mark]

theorem project_pair' (A : PairMatrix F n m) (s : UMP.Selection m)
    (i : Fin m) (b : Bool) :
    project [(config A s).mate (.inl (i,b)),Sum.inl (i,b)] = {i} := by
  cases b <;> simp [config,setup,project,mark]

end GMP.Search.Routes

