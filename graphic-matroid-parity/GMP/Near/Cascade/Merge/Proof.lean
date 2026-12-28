import GMP.Near.Cascade.Merge.Code

/-!
# The checked merge constructs the promised slice
-/

namespace GMP.Near.Cascade.Merge

open GMP.Cost GMP.Near.Fixed GMP.Reduction.ArrayCode

structure Progress (x : Source) (a : Page) (i : ℕ) (b : Page) : Prop where
  ext : Extends a b
  size : b.size = a.size+i
  seq : Sequence (streams x a) (sizes x) (rows b a.size) i

structure Done (x : Source) (a b : Page) : Prop where
  ext : Extends a b
  size : b.size = a.size+count x
  filled : Filled x b (a.size,count x)

variable {x : Source} {a b : Page} {i : ℕ}

theorem Progress.start (x : Source) (a : Page) : Progress x a 0 a :=
  ⟨.refl _,rfl,⟨rfl,fun _ lt => (Nat.not_lt_zero _ lt).elim⟩⟩

theorem Progress.push (p : Progress x a i b) (ok : Good x a) (lt : i < count x) :
    let z := next (streams x b) (sizes x) (rows b a.size i)
    Progress x a (i+1) (b.push z) := by
  rw [p.ext.streams ok.1]
  let z := next (streams x a) (sizes x) (rows b a.size i)
  have ext := Extends.push b z
  have last : rows (b.push z) a.size (i+1) = z := by
    simp [rows,← p.size]
  refine ⟨p.ext.trans ext,by rw [Array.size_push,p.size,Nat.add_assoc],p.seq.grow ?_ ?_⟩
  · intro j hj
    exact ext.row (by rw [p.size]; omega)
  rw [last]
  apply (p.seq.valid le_rfl).advance ok.2
  rw [p.seq.count le_rfl]
  exact lt

theorem Progress.finish (p : Progress x a (count x) b) (ok : Good x a) : Done x a b := by
  refine ⟨p.ext,p.size,⟨p.size.symm.le,rfl,ok.1.later p.ext,?_⟩⟩
  rw [p.ext.streams ok.1]
  exact p.seq

theorem merge_spec {F : Type} [Field F] [DecidableEq F]
    (p : Formula F header) (q : Formula F readStep) :
    ∃ C : ℕ, ∀ (x : Source) a, Good x a →
      let z := merge p q (x,a)
      Done x a z.1 ∧ z.2 ≤ C*(count x+1) := by
  obtain ⟨A,time⟩ := p.bounded
  obtain ⟨B,work⟩ := q.bounded
  refine ⟨A+B+9,?_⟩
  intro x a ok
  let args := (x,a.size,count x)
  have one (i) (lt : i < count x) b (s : Progress x a i b) :
      Progress x a (i+1) (tick q i args b).1 ∧ (tick q i args b).2 ≤ B+5 := by
    obtain ⟨eq,c⟩ := tick_eq q i args b
    rw [eq,c]
    exact ⟨s.push ok lt,Nat.add_le_add_right (work _) _⟩
  obtain ⟨done,cost⟩ := loop_bound (Progress x a) (Progress.start ..) one
  simp only [merge,Cost.bind,p.value,header]
  refine ⟨done.finish ok,?_⟩
  have outer := time (x,a)
  have le : count x*(B+5+2) ≤ (A+B+9)*count x :=
    (Nat.mul_le_mul_left _ (show B+5+2 ≤ A+B+9 by omega)).trans_eq (Nat.mul_comm ..)
  rw [Nat.mul_succ]
  unfold args at cost
  omega

theorem run_spec (F : Type) [Field F] [DecidableEq F] :
    ∃ C : ℕ, ∀ (x : Source) a, Good x a →
      let z := run F (x,a)
      Done x a z.1 ∧ z.2 ≤ C*(count x+1) :=
  merge_spec (headerFormula (F := F)) nextFormula

end GMP.Near.Cascade.Merge
