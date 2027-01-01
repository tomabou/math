import FastLDMI.Blocking.Pipe.Scalar.MoveEarlier

/-! New ordinary columns start at their own local index and the last global row block. The update touches exactly the indicated page entries. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

open Activation Pointer
namespace Mosaic
variable {N ℓ steps group width height : ℕ}
  {i' j' : Fin N} {row col : Fin n} {lane : Fin ℓ}
  {P R S T H Z : Finset (Fin N)}
  {M : Table N K} {p q χ : CursorMap n}

variable {l : Layout n ℓ N} {D : Finset (Fin ℓ)}

variable {k₀ k₁ : Keys n} {w : Screen n ℓ N V W K}

namespace Screen

variable {x₀ : Pulse n}

variable {Y₀ Y₁ : State n ℓ N} {z₀ z₁ : Pages n ℓ}

def blank (n steps : ℕ) : Keys n := ⟨Fin.val,fun _ => steps⟩

def reset (l : Layout n ℓ N) (steps : ℕ) (H : Finset (Fin N))
    (v : Fin ℓ) (b : Keys n) : Keys n :=
  ⟨fun i => if l.site v i ∈ H then i.val else b.here i,
    fun i => if l.site v i ∈ H then steps else b.far i⟩

theorem blank_ok : Bounded steps (blank n steps) := ⟨fun _ => le_rfl,fun _ _ => le_rfl⟩

theorem reset_ok (e : Bounded steps k₀) :
    Bounded steps (reset l steps H lane k₀) := by
  constructor
  · intro i
    simp only [reset]
    split
    · exact le_rfl
    exact e.localBound _
  intro i
  simp only [reset]
  split
  · exact fun _ => le_rfl
  exact e.remoteBound _

theorem open_col (g : w.Price t δ r) (y : w.Good P S R)
    (m : w.layout.site lane col ∈ P \ S)
    (p : k₀.here col = col.val) (q : k₀.far col = w.steps) :
    Ceiling w.layout w.table.value R lane w.table.width k₀ col := by
  constructor
  · intro i h
    rw [p]
    have z := y.paths.2.2.2 _ m _ h.1 h.2
    exact Nat.lt_of_add_lt_add_left (Fin.lt_def.mp z)
  intro _ i _
  rw [q,chunkIndex,Nat.div_lt_iff_lt_mul g.cost.large,mul_comm]
  exact lt_of_lt_of_le i.isLt g.enough

theorem blank_cover (g : w.Price t δ r) (y : w.Good P S R) :
    w.Cover P S R (fun _ => blank n w.steps) :=
  fun _ => ⟨blank_ok,fun _ m => open_col g y m rfl rfl⟩

end Screen

end Mosaic

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
