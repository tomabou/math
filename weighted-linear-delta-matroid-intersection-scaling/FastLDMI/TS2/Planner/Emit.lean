import FastLDMI.TS2.Planner.Walk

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
variable {emit : Maker V K a}

/-- Postorder with a shared suffix. Fuel is a public depth bound, and
each recursive call descends to a strictly smaller component. -/
def emitTree (v : Ambient.Layout V) (d : Fin a → V) (γ : V → Fin a) : ℕ → Maker V K a
  | 0 => fun _ _ _ Q => ref Q
  | k+1 => fun C h t Q => do
    let _ ← ref (k+1)
    let _ ← ref k
    walk v (emitTree v d γ k) d γ C h t Q

theorem emit_ok (b : Good o mode E d γ D P) (v : Ambient.Layout V) (fuel : ℕ) :
    Correct o mode E d γ D P fuel (emitTree v d γ fuel) := by
  induction fuel with
  | zero =>
    intro C h q L t _ a₀ u
    have z := card_pos.mpr ⟨_,member u⟩
    omega
  | succ k ih =>
    intro C h q L t y a₀ u Q
    obtain ⟨n,w,r⟩ := walk_ok b ih y a₀ u v Q
    rw [emitTree]
    exact (Pulse.local_read (Pulse.local_read w)).mono (by omega)

end Planner

end
end FastLDMI.TS2
