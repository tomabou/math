import FastLDMI.Blocking.Pipe.Scalar.Advance

/-! An obstruction is a cut witnessed by true replay cursors. Its witnesses avoid all the selected roots. This gives closure under every tentative parent, including those discarded before the replay. -/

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

variable {β₀ β₁ β₂ : Plan n}

structure Obstruction (A : Readout n I K) (F U : Finset (Fin n)) (p : CursorMap n)
    (D S : Finset (Fin n)) (q : CursorMap n) : Prop where
  small : S ⊆ U
  within : ∀ j ∈ S, q j ≤ p j
  witness : ∀ j ∈ S, q j ≠ 0 → ∃ i, A.yes (F \ D) j i ∧ q j = i.val+1
  trap : ∀ j ∈ S, ∀ i, A.yes F j i → i.val < p j → q j ≤ i.val+1 → i ∈ S

theorem Obstruction.lower (t : Obstruction A F U p D S q) (v : Tentative A F U p C β₀)
    (a : Finished A F U m β₀ α₀) (d : β₀.D ⊆ D) (j : Fin n) (e : j ∈ S) :
    q j ≤ α₀.pos j := by
  by_cases z : q j = 0
  · rw [z];exact Nat.zero_le _
  obtain ⟨i,g,r⟩ := t.witness _ e z
  have k := mem_sdiff.mp g.1
  have y : A.yes (F \ β₀.D) j i :=
    ⟨mem_sdiff.mpr ⟨k.1,fun l => k.2 (d l)⟩,g.2⟩
  rw [r]
  exact v.covers a j i y (r ▸ t.within j e : i.val + 1 ≤ p j)

theorem Obstruction.closes (t : Obstruction A F U p D S q)
    (v : Tentative A F U p C β₀) (a : Finished A F U m β₀ α₀) (d : β₀.D ⊆ D) :
    closed α₀.links S := by
  intro j e i h
  obtain ⟨y,r⟩ := (a.atIndex j).points _ h
  have l := (a.atIndex j).lower.trans (v.lower j)
  have z := t.lower v a d j e
  exact t.trap j e i ⟨(mem_sdiff.mp y.1).1,y.2⟩ (by omega) (by omega)

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
