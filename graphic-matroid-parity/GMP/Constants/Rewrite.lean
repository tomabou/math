import GMP.Constants.Body
import GMP.Constants.Prepare
import GMP.Execution.Physical

/-!
# Eliminate every index literal larger than one

The new program uses an input-independent initialization followed
by exactly the old sequence of scalar events, on every argument.
-/

namespace GMP.Execution.Constants

variable {F X Y : Type} [Field F] [DecidableEq F]

def initial (ks : List ℕ) : List Event := loadEvents ks ++ [.assign]

theorem initial_length (ks : List ℕ) : (initial ks).length = budget ks + 1 := by
  rw [initial,List.length_append,loadEvents_length]
  rfl

/-- The pool is initialized on the unit argument. Only the second
program sees both the tuple and the original input. -/
theorem eliminate (p : Code F X Y) :
    ∃ q : Code F X Y, literals q = [] ∧
      ∀ x, q.eval x = ((p.eval x).1,initial (literals p) ++ (p.eval x).2) := by
  obtain ⟨b,clean,equal⟩ := body p (List.Subset.refl _)
  let setup : Code F X (Pool (literals p) × X) :=
    .input (.save .unit (.lit .unit ()))
      (.output (.frame (loadPool F (literals p))) .swap)
  refine ⟨.pipe setup (.output b .snd),?_,?_⟩
  · simp [setup,literals,transfer,view,fields,loadPool_clean,clean]
  simp [setup,Code.eval,Transfer.run,ReadView.run,join,carry,post,
    loadPool_eval,equal,initial,attach]

/-- Equivalence on the execution rules with the exact fixed prefix.
The output and the suffix refer to the same original run. -/
theorem runs (p : Code F X Y) :
    ∃ q : Code F X Y, literals q = [] ∧
      ∀ x y events, q.Executes x (y,events) ↔
        ∃ rest, p.Executes x (y,rest) ∧ events = initial (literals p) ++ rest := by
  obtain ⟨q,clean,equal⟩ := eliminate p
  refine ⟨q,clean,?_⟩
  intro x y events
  simp only [Code.executes_iff,equal,Prod.mk.injEq]
  constructor
  · rintro ⟨rfl,eq⟩
    exact ⟨_,rfl,eq.symm⟩
  rintro ⟨rest,eq,rfl⟩
  rw [eq]
  exact ⟨rfl,rfl⟩

end GMP.Execution.Constants
