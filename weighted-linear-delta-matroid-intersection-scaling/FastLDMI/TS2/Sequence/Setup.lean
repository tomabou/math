import FastLDMI.TS2.Moves.Plan
import FastLDMI.TS2.Ledger.Bound

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Sequence

open Physical
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P : Input V K} {L M J : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C S : Finset V} {D : V → Prop} {h i j : V} {φ : V → K} {l : ℤ} {mode : Bool}
    {a n m r : ℕ} {d : Fin a → V} {e : Fin n → V} {γ : V → Fin a}
    {X Y : Info V K} {z y z₀ : State a K}

open Atlas
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time)
variable [DecidableEq K]

variable {ρ : Fin n → Fin a} {k : Fin n}

variable {E : ℕ} {o : Local.Desk K} {p : Physical.Place a n m}

open Small Isle Moves
variable {Q R : Queue a K}

def across (C : Finset V) (g : V → V) (S : Finset V) (i : V) := i ∈ C ∧ g i ∈ S

structure Valid (o : Local.Desk K) (mode : Bool) (E : ℕ) (d : Fin a → V)
    (γ : V → Fin a) (P : Input V K) (C : Finset V) (h : V)
    (q : V → ℤ) (L : Matrix V V K) (Q : Queue a K) : Prop where
  mass : Clock.mass Q ≤ Ledger.cost C
  run : ∀ z, Leaf.Pending d (inside C) z → ∃ y,
    Kept d (inside C) z y ∧ Solved mode P (inside C) h q L (snap d γ y) ∧
    Run o mode E Q z y

structure Forest (o : Local.Desk K) (mode : Bool) (E : ℕ) (d : Fin a → V)
    (γ : V → Fin a) (P : Input V K) (C : Finset V) (x : Bed V K)
    (L : Matrix V V K) (S : Finset V) (Q : Queue a K) : Prop where
  mass : Clock.mass Q ≤ Ledger.total C x.m S
  run : ∀ z, Leaf.Pending d (across C x.m S) z → ∃ y,
    Kept d (across C x.m S) z y ∧ (∀ i ∈ S,
      Solved mode P (inside (part C x.m i)) i x.q L (snap d γ y)) ∧
    Run o mode E Q z y

theorem Forest.empty :
    Forest o mode E d γ P C x L ∅ [] :=
  ⟨Nat.zero_le _,fun z _ => ⟨z,Kept.self d _ z,by simp,.nil _ _⟩⟩

end Sequence

end
end FastLDMI.TS2
