import FastLDMI.TS2.Output.Read

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Output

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

open Pulse (fill fill_val fill_time cell cell_val cell_time mask mask_val mask_le)
open Compress
variable {t : Twig V K} {s : Store V K} {v : Axis V}
    {N T w : ℕ} {u : V ≃ Fin a}

def expand (v : Axis V) (u : V ≃ Fin a) (z : State a K) := do
  let A ← ref z.grade
  let B ← ref z.pick
  let M ← fill v v fun i j => do
    let x ← read (⇑u) i
    let y ← read (⇑u) j
    cell A x y
  let b ← picks v u B
  Pulse.join M b

theorem relabel (v : Axis V) (u : V ≃ Fin a) : v.len = a := by
  rw [Axis.length_eq,Fintype.card_congr u,Fintype.card_fin]

theorem expand_val (v : Axis V) (u : V ≃ Fin a) (z : State a K) :
    (expand v u z).val =
      ((snap u.symm u z).grade,(snap u.symm u z).output) := by
  apply Prod.ext
  · ext i j
    simp [expand,fill_val,Pulse.read,Pulse.join,snap]
  ext i j
  simp [expand,Pulse.join,picks_val,snap]

theorem expand_time (v : Axis V) (u : V ≃ Fin a) (z : State a K) :
    (expand v u z).time ≤ 500*(a+1)^2 := by
  have p := picks_time v u z.pick
  have t := fill_time v v (p:=fun i j => do
    let x ← read (⇑u) i
    let y ← read (⇑u) j
    cell z.grade x y) (n:=15) (fun _ _ => le_rfl)
  rw [relabel v u] at p t
  simp only [expand,bind_time,ref_time,ref_val,Pulse.join]
  linarith [Nat.zero_le (a*a)]

end Output

end
end FastLDMI.TS2
