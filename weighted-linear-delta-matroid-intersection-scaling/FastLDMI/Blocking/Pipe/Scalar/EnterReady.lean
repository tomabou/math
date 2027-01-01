import FastLDMI.Blocking.Pipe.Scalar.Mount

/-! The local slab routine returns exactly the true live bit mask and resolves all active cursor winners. The opening and closing balances appear on opposite sides of the price bound. -/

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

def keys (x : Pulse n) : Keys n := ⟨x.pos,x.cross⟩

def charge (t steps : ℕ) (b : Keys n) :=
  Inquiry.balance t steps b.here b.far

theorem enter_ok (a : w.layout.Prefix Z R lane) (g : w.Price t δ r)
    (b : w.Ready P S R lane k₀) (d : w.Good P S R) :
    (w.enter lane P S Z k₀).value.live = w.layout.portion lane R ∧
    w.Resolved P S R lane (keys (w.enter lane P S Z k₀).value) := by
  obtain ⟨χ,v⟩ := (g.available lane Z).answers
  have e : w.Updated P S R Z lane k₀ χ (w.enter lane P S Z k₀).value := by
    simp only [enter_eq]
    exact Inquiry.recheck_stable (g.available _ _) v (b.admits a v)
      (d.ground b a v) w.layout.positive
  exact ⟨e.live,e.resolved a v g b d⟩

theorem enter_time (a : w.layout.Prefix Z R lane) (g : w.Price t δ r)
    (b : w.Ready P S R lane k₀) (d : w.Good P S R) :
    (w.enter lane P S Z k₀).cost*w.table.group*n +
      charge t w.steps (keys (w.enter lane P S Z k₀).value) ≤
    charge t w.steps k₀ + Inquiry.term t w.steps w.table.group n +
      (85+n*20)*w.table.group*n := by
  obtain ⟨χ,v⟩ := (g.available lane Z).answers
  have e := Inquiry.recheck_time (g.available _ _) v (b.admits a v)
      (d.ground b a v) (g.price _ _) (g.lengths _) g.small
  simp only [enter_eq,add_mul]
  rw [Nat.add_assoc,Nat.add_comm]
  exact Nat.add_le_add_right e _

end Screen

end Mosaic

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
