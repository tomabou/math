import FastLDMI.TS2.Volume.Total
import FastLDMI.TS2.Rates.Digits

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

def zero (a : ℕ) (K : Type) [Field K] : State a K := ⟨1,fun _ => 0,fun _ _ => false⟩

theorem pending (d : Fin a → V) (D : V → Prop) :
    Leaf.Pending d D (zero a K) :=
  ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩

def identity (a : ℕ) (K : Type) [Field K] :=
  fill (Strip.fin a) (Strip.fin a) fun i j => do
    let b ← Pulse.equal (Strip.fin a) i j
    test b (fun _ => ref (1 : K)) (fun _ => ref 0)

set_option maxHeartbeats 45000 in
theorem identity_ok (a : ℕ) (K : Type) [Field K] :
    (identity a K).Ensures (· = 1) (6+a*(8+a*11)) := by
  constructor
  · ext i j
    simp [identity,fill_val,Pulse.equal,test_val,Matrix.one_apply]
  unfold identity
  apply le_trans (fill_time _ _ (n:=7) ?_)
  · rw [Strip.fin_len]
  intro i j
  simp [bind_time,Pulse.equal,test_time]

def init (a : ℕ) (K : Type) [Field K] := do
  let A ← identity a K
  let w ← tab (Strip.fin a) fun _ => ref 0
  let b ← tab (Strip.fin a) fun _ => tab (Strip.fin a) fun _ => ref false
  let y ← Pulse.join w b
  let u ← Pulse.join A y
  ref (State.mk u.1 u.2.1 u.2.2)

theorem init_ok (a : ℕ) (K : Type) [Field K] :
    (init a K).Ensures (· = zero a K) (300*(a+1)^2) := by
  obtain ⟨r,t⟩ := identity_ok a K
  have i := tab_le (Strip.fin a) (p:=fun _ => ref (0 : ℕ)) (n:=1) (fun _ => le_rfl)
  have j := tab_le (Strip.fin a) (p:=fun _ => ref false) (n:=1) (fun _ => le_rfl)
  have k := tab_le (Strip.fin a) (p:=fun _ => tab (Strip.fin a) fun _ => ref false) (fun _ => j)
  rw [Strip.fin_len] at i k
  simp only [init,Pulse.Ensures,bind_val,bind_time,r,ref_val,ref_time,Pulse.join]
  exact ⟨rfl,by linarith [Nat.zero_le (a*a)]⟩

end Output

end
end FastLDMI.TS2
