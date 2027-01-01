import FastLDMI.Blocking.Pipe.Scalar.ScalarProbe

/-! A descending scan of the held rows sees each reserved coordinate once. It never materializes a full deferred column. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

variable [Fintype I] [Fintype X]
    {P Q R J B₁ B₂ : Type} {m n t u : ℕ}
    {f : P → Q} {g : P → R} {h : P → J}


open MM (Result)

open Control
namespace RestorePlan
variable {δ : ℕ} {ρ : I → K} {aPlan : Plan I K} {M P₀ P₁ : Finset I}

def downward (δ : ℕ) (A : I → I → K) (U : Finset I) (Z : Finset I) :
    List I → (I → K) → Result (Finset I)
  | [],_ => ⟨Z,test1+produce 1⟩
  | i::js,x =>
    if i ∈ U then
      let z := probe δ x i
      if z.value = 0 then
        let t := downward δ A U Z js x
        ⟨t.value,readNode 2+fetch1+test1+callWith 3+z.cost+test1+callWith 6+t.cost+produce 1⟩
      else
        let t := downward δ A U Z js (A i)
        ⟨insert i t.value,readNode 2+fetch1+test1+callWith 3+z.cost+test1+
          fetch1+callWith 6+t.cost+store1+produce 1⟩
    else
      let t := downward δ A U Z js x
      ⟨t.value,readNode 2+fetch1+test1+callWith 6+t.cost+produce 1⟩

def highToLow (o : Arms.Dag.Order I) := o.axis.indices.reverse

def pathRun (o : Arms.Dag.Order I) (δ : ℕ) (A : I → I → K)
    (U : Finset I) (x : I → K) :=
  let z := invoke (clearCode K o.axis) ()
  let t := downward δ A U z.value (highToLow o) x
  Result.mk t.value (callWith 1+z.cost+callWith 6+t.cost+produce 1)

theorem downward_value (tri : Tri A) (q : U ⊆ L \ S) (l : List I)
    (ord : l.Pairwise (· > ·)) (cover : ∀ i ∈ U, x i ≠ 0 → i ∈ l)
    (below : ∀ i ∈ l, ∀ j, j < i → j ∈ l) :
    Path A S U x (downward δ A U ∅ l x).value := by
  intro v
  induction l generalizing x with
  | nil =>
    apply Climb.stop
    intro i m
    by_contra! k
    exact List.not_mem_nil (cover i m k)
  | cons i is ih =>
    obtain ⟨last,rest⟩ := List.pairwise_cons.mp ord
    have tail : ∀ a ∈ is, ∀ j, j < a → j ∈ is := fun a e j f =>
      (List.mem_cons.mp (below a (List.mem_cons_of_mem _ e) j f)).resolve_left
        (f.trans (last _ e)).ne
    rw [downward]
    by_cases m : i ∈ U
    · rw [if_pos m]
      dsimp only
      rw [probe_value]
      split
      next z =>
        exact ih rest (fun j n h => (List.mem_cons.mp (cover j n h)).resolve_left
          (by rintro rfl;exact h z)) tail
      next z =>
        refine Climb.step (i:=i) ⟨m,z,?_⟩ ?_
        · intro j n h
          rcases List.mem_cons.mp (cover j n h) with rfl|h'
          · exact le_rfl
          exact (last _ h').le
        · have h : Route.tagged S A v i = Route.offer (A i) := by
            exact if_neg (mem_sdiff.mp (q m)).2
          rw [h]
          refine ih rest ?_ tail
          intro j n h
          have t : j < i := lt_of_not_ge (fun e => h (tri i j e))
          exact (List.mem_cons.mp (below i List.mem_cons_self j t)).resolve_left t.ne
    rw [if_neg m]
    exact ih rest (fun j n h => (List.mem_cons.mp (cover j n h)).resolve_left
      (by rintro rfl;exact m n)) tail

end RestorePlan

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
