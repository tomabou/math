import FastLDMI.Blocking.Pipe.Scalar.SweepFlow

/-! Unvisited positions are untouched, and every parent link is directed strictly towards an unvisited vertex. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

namespace Activation
variable {U F S D T R J H : Finset (Fin n)} {u v y z : Fin n}
  {p q f w b h e : CursorMap n} {links : Fin n → Option (Fin n)}

variable {r₀ r₁ : Refund n}

variable [LinearOrder I] [Fintype I] {A : Readout n I K} {a₀ a₁ : Find n}

variable {choice other : Option (Fin n)} {offer : Bid n}

variable {α₀ α₁ : Sweep n}

theorem Inward.record (g : Inward A F U m p h S α₀)
    (a : ∀ i ∈ S, u < i) (w : Below p)
    (b : Receipt A F U u m (p u) (α₀.cash u) α₀.pick offer) :
    Inward A F U m p h (insert u S) (α₀.record u offer) := by
  have z : u ∉ S := fun e => lt_irrefl u (a _ e)
  obtain ⟨q,l,t⟩ := b
  constructor
  · intro i e
    obtain ⟨d,o⟩ := not_or.mp (mt mem_insert.mpr e)
    simp only [Sweep.record,Function.update_of_ne d,g.fresh _ o]
  · intro i e
    change offer.pick = some i at e
    rcases t with d|d
    · exact mem_insert_of_mem (g.chosen _ (d.symm.trans e))
    · exact mem_insert.mpr (Or.inl (Option.some.inj (e.symm.trans d.1)))
  · exact incoming z g
  · intro i e
    rcases mem_insert.mp e with rfl|d
    · rw [held q (w _) le_rfl]
      simpa only [Sweep.record,Function.update_self] using l
    have y := a i d
    rw [held q (w _) y.le]
    simp only [Sweep.record,Function.update_of_ne y.ne',g.settled _ d]
  intro i e
  rcases mem_insert.mp e with rfl|d
  · simpa only [Sweep.record,Function.update_self] using q
  have y := (a i d).ne'
  simp only [Sweep.record,Function.update_of_ne y]
  exact mailed (g.valid _ d) t y

theorem Inward.next (g : Inward A F U m p h S α₀)
    (a : ∀ i ∈ S, u < i) (w : Below p) :
    Inward A F U m p h (insert u S) (down A F U m u α₀).value := by
  have z : u ∉ S := fun e => lt_irrefl u (a _ e)
  apply g.record a w
  nth_rw 1 [← g.fresh _ z]
  exact receipt_ok (by rw [g.fresh _ z];exact le_trans (w _) u.isLt.le)
    (fun j => z (g.chosen _ j))

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
