import RPrograms
import RBounds

/-!
# Deterministic polynomial-time commutative rank

The input is an affine rectangular pencil. Each variable coefficient
has rank at most two. The constant matrix is unrestricted.

One set of finite commands works for all dimensions, fields and inputs.
Finishes bounds the weight of the scalar events and visits by B,
and the full instruction count by c.factor * (B+1). The positive
factor depends only on the fixed syntax. The rational clause also
bounds integer sizes.
-/
set_option autoImplicit false
namespace SymbolicRank.Indexed
open Uniform Edmonds

variable {F : Type} [Field F] [DecidableEq F] {m n p : ℕ}

/-- The first returned word is the symbolic rank over the original field.
The other three arrays specify a point and a maximal nonsingular minor. -/
def Solves (c : Cmd) (s : Tape F) (u : Input m n p F) (B : ℕ)
    (P : Answer m n p → Prop) :=
  Finishes c (dims m n p) s B (fun d =>
    d.fst.nat = commRank (pencilMatrix u.A u.B) ∧ ∃ a, answer a d ∧ P a)

theorem Implements.solves {c : Cmd} {alg : Algorithm} {s : Tape F} {u : Input m n p F}
    {B : ℕ} {P : Answer m n p → Prop} (h : Implements c alg)
    (v : Verified (alg m n p) s B P)
    (rank : ∀ a, P a → commRank (pencilMatrix u.A u.B) = a.rank) :
    Solves c s u B P := by
  obtain ⟨safe,cost,⟨a,rep,ok⟩,stop⟩ := (h m n p).finishes v
  refine ⟨safe,cost,⟨?_,a,rep,ok⟩,stop⟩
  exact (congrArg (fun w : Word => w.fst.nat) rep).trans (rank a ok).symm

/-- The general algorithm needs only the base field. A supplied grid
enables a shorter computation. The rational algorithm generates its
grid internally and requires no bit-length advice. -/
structure Specification (c : Controllers) : Prop where
  implements : Realizes c
  arbitrary : ∀ (m n p : ℕ) (F : Type) [Field F] [DecidableEq F]
      (u : Input m n p F), u.rankTwo →
    Solves c.anyField (Tape.init u.data) u (generalBound m n p) u.validOverAux
  supplied : ∀ (m n p : ℕ) (F : Type) [Field F] [DecidableEq F]
      (u : Input m n p F) (g : Fin (gridSize m) → F),
    u.rankTwo → Function.Injective g →
    Solves c.withGrid (Tape.init (fullData (u,g))) u (fastBound m n p)
      (fun a => a.Valid u.A u.B (firstThree g))
  rational : ∀ (m n p : ℕ) (u : Input m n p ℚ), u.rankTwo →
    Solves c.overQ (Tape.init u.data) u (fastBound m n p)
      (fun a => a.Valid u.A u.B rationalPoint) ∧
    SmallRationals c.overQ (dims m n p) (Tape.init u.data) u.limit

theorem Realizes.spec {c : Controllers} (h : Realizes c) : Specification c where
  implements := h
  arbitrary m n p F _ _ u r := by
    letI := trivialHeight F
    exact h.anyField.solves (Checks.arbitrary u r (fun _ => rfl)).verified (fun _ ok => ok.1)
  supplied m n p F _ _ u g r ig := by
    letI := trivialHeight F
    exact h.withGrid.solves (Checks.supplied u r g ig (fun _ => rfl)).verified (fun _ ok => ok.1)
  rational m n p u r := by
    have v := Checks.rational u r
    exact ⟨h.overQ.solves v.verified (fun _ ok => ok.1),
      (h.overQ m n p).rat v.verified (v.ratSizes (input_bits u))⟩

end SymbolicRank.Indexed

namespace SymbolicRank

/-- Main theorem. The controller is chosen before the dimensions,
the field, the inputs or any bound on the input bit lengths. -/
theorem edmonds_rank_two :
    ∃ c : Indexed.Controllers, c = Indexed.algorithms ∧ Indexed.Specification c :=
  ⟨Indexed.algorithms,rfl,Indexed.realized.spec⟩

end SymbolicRank

#print axioms SymbolicRank.edmonds_rank_two
