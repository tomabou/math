import Edmonds

/-!
# Using the main theorem

Three projections of the theorem. These examples require no access to
the implementation of the search or the proofs of its subroutines.
-/
set_option autoImplicit false
open SymbolicRank SymbolicRank.Edmonds SymbolicRank.Uniform SymbolicRank.Indexed

example {m n p : ℕ} (u : Input m n p ℚ) (h : u.rankTwo) :
    let r := algorithms.overQ.run (dims m n p) (Tape.init u.data)
    r.val.fst.nat = commRank (pencilMatrix u.A u.B) ∧
    r.cost ≤ algorithms.overQ.factor * (2*10^29+1) * (m+n+p+1)^14 ∧
    ∀ i : Fin r.tape.data.size, ratBinarySize r.tape.data[i.val] ≤ 2*u.limit+3 := by
  obtain ⟨c, rfl, spec⟩ := edmonds_rank_two
  obtain ⟨ok, small⟩ := spec.rational m n p u h
  exact ⟨ok.2.2.1.1, Finishes.fast ok, small.cells⟩

example {m n p : ℕ} {F : Type} [Field F] [DecidableEq F]
    (u : Input m n p F) (h : u.rankTwo) :
    let r := algorithms.anyField.run (dims m n p) (Tape.init u.data)
    r.val.fst.nat = commRank (pencilMatrix u.A u.B) ∧
    r.cost ≤ algorithms.anyField.factor * (2*10^230+1) * (m+n+p+1)^155 := by
  obtain ⟨c, rfl, spec⟩ := edmonds_rank_two
  have ok := spec.arbitrary m n p F u h
  exact ⟨ok.2.2.1.1, Finishes.general ok⟩

example {m n : ℕ} {F : Type} [Field F] [DecidableEq F]
    (u : Input m n n F) (h : u.rankTwo) (g : Fin (gridSize m) → F) (hg : Function.Injective g)
    (hm : m ≤ n^2) :
    let r := algorithms.withGrid.run (dims m n n) (Tape.init (fullData (u,g)))
    r.cost ≤ algorithms.withGrid.factor * (2*10^29+1) * (n+1)^25 := by
  obtain ⟨c, rfl, spec⟩ := edmonds_rank_two
  exact Finishes.square hm (spec.supplied m n n F u g h hg)

