import FastLDMI.TS2.Sequence.Whole
import FastLDMI.TS2.Loom.Supply

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Planner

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

open Pulse (collect vector restrict vector_time vector_val restrict_val restrict_time cons join)
open Compress
variable {t : Twig V K} {c : V → Twig V K} {fuel : ℕ} {v : Ambient.Layout V} {g : List V}

abbrev Maker (V K : Type) (a : ℕ) :=
  Finset V → V → Twig V K → Queue a K → Pulse (Queue a K)

def rate (V : Type) [Fintype V] := 8000 * (Fintype.card V + 1)

def More (Q : Queue a K) (p : Queue a K → Prop) (R : Queue a K) :=
  ∃ Y, R = Y++Q ∧ p Y

structure Good (o : Local.Desk K) (mode : Bool) (E : ℕ) (d : Fin a → V)
    (γ : V → Fin a) (D : V → Prop) (P : Input V K) : Prop where
  live : o.Valid mode a E
  grid : Grid D d γ
  alt : Alt P.mat
  honest : Honest P

def Correct (o : Local.Desk K) (mode : Bool) (E : ℕ) (d : Fin a → V)
    (γ : V → Fin a) (D : V → Prop) (P : Input V K) (fuel : ℕ)
    (emit : Maker V K a) :=
  ∀ {C : Finset V} {h : V} {q : V → ℤ} {L : Matrix V V K} {t : Twig V K},
    (∀ i ∈ C, D i) → C.card ≤ fuel → Real P (inside C) h q L t → ∀ Q,
    (emit C h t Q).Ensures (More Q (Sequence.Valid o mode E d γ P C h q L))
      (rate V * Ledger.cost C)

theorem root (r : Leaf.Form P (inside C) h q L) : h ∈ C := by
  cases r with
  | point b => exact (b.singleton _).mpr rfl
  | pair b => exact (b.two _).mpr (.inl rfl)

theorem member (r : Real P (inside C) h q L t) : h ∈ C := by
  cases r with
  | point b => exact (b.singleton _).mpr rfl
  | pair b => exact (b.two _).mpr (.inl rfl)
  | fork b _ => exact b.center

end Planner

end
end FastLDMI.TS2
