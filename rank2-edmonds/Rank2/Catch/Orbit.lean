import Rank2.Catch.Move
/-! Closed walks of the assignment and products over intervals. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m

open History
variable {α β γ : Fin 2} {g : Gauge K} {h h' : ℕ} {l l' : Log m K} {H : Flat m K}
  {C : Route m} {t : Eqn m K} {o : Policy m} {U₀ : Cover m}

namespace Chase
open Finset
open scoped Classical
variable {σ : Equiv.Perm (Line m)} {u₀ : Cover m}


def jump (u : Cover m) (e : T) (n : ℕ) := (next u)^[n] e

@[simp] theorem jump_zero (u : Cover m) (e : T) : jump u e 0 = e := rfl
@[simp] theorem jump_one (u : Cover m) (e : T) : jump u e 1 = next u e := rfl

theorem jump_add (u : Cover m) (e : T) (p q : ℕ) :
    jump u e (p+q) = jump u (jump u e p) q := by
  rw [add_comm]
  exact Function.iterate_add_apply _ _ _ _

theorem jump_off (hl : l.Sound g h) (he : e ∉ l.flat.live) (n : ℕ) :
    jump l.page e n ∉ l.flat.live := by
  induction n with
  | zero => exact he
  | succ n ih => rw [jump_add,jump_one]; exact all_next hl ih

def gain (l : Log m K) (e : T) (n : ℕ) := ∏ i ∈ range n, step l (jump l.page e i)

@[simp] theorem gain_zero (l : Log m K) (e : T) : gain l e 0 = 1 := by simp [gain]
@[simp] theorem gain_one (l : Log m K) (e : T) : gain l e 1 = step l e := by simp [gain]

theorem gain_add (l : Log m K) (e : T) (p q : ℕ) :
    gain l e (p+q) = gain l e p * gain l (jump l.page e p) q := by
  simp only [gain,prod_range_add,jump_add]

def Checks (l : Log m K) (v : T → K) (e : T) (n : ℕ) :=
  v e = gain l e n * v (jump l.page e n)

@[simp] theorem check_zero (l : Log m K) (v : T → K) (e : T) : Checks l v e 0 := by
  simp [Checks]

theorem check_one (hl : l.Sound g h) (ho : l.recs (pick l.page e) = some o) :
    Checks l v e 1 ↔ (o.ends.eqn (l.raw (pick l.page e))).Holds v := by
  rw [Checks,gain_one,jump_one,meaning hl,violation ho]

theorem Checks.add (h₁ : Checks l v e p) (h₂ : Checks l v (jump l.page e p) q) :
    Checks l v e (p+q) := by
  unfold Checks at *
  rw [gain_add,jump_add,mul_assoc,←h₂,h₁]

theorem checks_all (hl : l.Sound g h)
    (hv : ∀ i < n, (pins l *ᵥ v) (pick l.page (jump l.page e i)) = 0) :
    Checks l v e n := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply (ih (fun _ hi => hv _ (by omega))).add
    rw [Checks,gain_one,jump_one,meaning hl]
    exact hv _ (by omega)

end Chase
end Rank2.Local

