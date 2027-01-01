import FastLDMI.Tier.Tiny.Order

/-! # Paying for each repair from the width and the changed support -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Tiny
open Polar Arbor Sectional Numeric Scaling Traverse Pulse Rewrite Install Numeric.Dynamic Flux Service Panel Tail
noncomputable section
variable {T I K : Type} [DecidableEq T] [DecidableEq I] [Fintype T] [Fintype I] [Field K]
  {A : Mat (Axes T I) K} {c : Record I} {U t : Finset T} {p : T → ℤ} {w : I → ℤ}
  {P Q : Book (Axes T I) K} {u u₀ : Store (Axes T I) K} {Y Z : Bin (Axes T I) K}
  {M N : Polar.Change (Axes T I) K} {C d : Finset I}
  {D : Finset (Axes T I)} {x : Traverse.State (Axes T I) K}
  {S : Selection (Axes T I) K} {o : Axes T I → ℤ}

variable {m k : ℕ} {e : Axes T I ≃ Fin m} {r : Axis (Axes T I)}
  {F : Stream.Jobs (Axes T I) K k} {J : Finset (Fin m)}
  {X : Stream.Square K m k} {R : Matrix (Fin k) (Fin m) K} {v : Reform.Archive K k m}
  {policy : Policy} {z : Route.Locus policy F} {θ : Axes T I → Axes T I}

variable {a b : ℕ} {L G W d₀ H M₀ N₀ u' s' : ℕ}
  {S₀ T₀ B₀ C₀ ε : ℝ} {g₀ : MM.Kernels}
  {f : Snapshot T I K} {j : Stream.Report (Axes T I) K r.len}


variable {V : Type} {B : Numeric.Tree T V} {α : I → ℤ} {y y' : Face T I K}
  {want : Bool} {o₀ v₀ w₀ : Finset I} {base : I → Mark} {g : Snapshot T I K}

variable {a₀ : Axis T} {b₀ : Axis I} {pick : Picker T I K} {tax : Tariff}
  {l d₁ l₁ d₂ n c₁ c₂ k₀ : ℕ} {mode : Adapt.Mode} {y₀ : Snapshot T I K}

variable {A' R₀ : Mat (Axes T I) K} {β : I → ℤ}
  {γ h : ℕ} {r₀ : Record I}

variable {u₁ u₂ : Memory T I K} {cost paid : ℕ}

variable {cfg : Solver T I K} [DecidableEq K]


variable {alg : Edit (Axes T I) K} {loc : Site T I K} {κ s R₁ : ℕ}
    {L₁ : Polar.Change (Axes T I) K}

variable {ticketCost : ℕ}


def tariff (t n m : ℕ) := (230+4*t)*n*m

private theorem square {n m t : ℕ} (p : 0 < n) (v : n ≤ m^2) :
    100+n*130+t*(n+1)^2 ≤ tariff t n m * m := by
  have a : (n+1)^2 ≤ 4*n*m^2 := by
    have j := Nat.pow_le_pow_left (show n+1 ≤ 2*n by omega) 2
    have k := Nat.mul_le_mul_left n v
    linarith
  have b : 100+n*130 ≤ 230*n*m^2 := by
    have d : 1 ≤ m^2 := p.trans_le v
    have j := Nat.mul_le_mul_left n d
    linarith
  unfold tariff
  linarith [Nat.mul_le_mul_left t a]

theorem charged {n m t d : ℕ} (p : 0 < n) (v : n ≤ m^2) (b : tariff t n m ≤ κ) :
    100+n*130+Tiny.bill t n m R₁ s (2*d) ≤ κ*(m*Dispatch.root (R₁*s)+d) := by
  have x := (square (t:=t) p v).trans (Nat.mul_le_mul_right _ b)
  have y : (2*t)*n*m ≤ κ := by
    unfold tariff at b
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (show 2*t ≤ 230+4*t by omega))).trans b
  have u := Nat.mul_le_mul_left (100+n*130) (Dispatch.root_pos (R₁*s))
  have g : 100+n*130 ≤ (100+n*130)*Dispatch.root (R₁*s) :=
    Nat.le_mul_of_pos_right _ (Dispatch.root_pos _)
  unfold Tiny.bill
  linarith [Nat.mul_le_mul_right (Dispatch.root (R₁*s)) x,Nat.mul_le_mul_right d y]

theorem repairs (b : Tail.Ready cfg N₀ u' γ)
    (room : Fintype.card I + Fintype.card I ≤ Fintype.card T)
    (a : ∀ s, Serves alg s R₁ ticketCost N₀ cfg.threshold)
    (x : Strong loc) (budget : tariff ticketCost N₀ cfg.threshold ≤ κ)
    (base : 300*unit cfg γ N₀ ≤ κ) :
    Repairs cfg (price cfg alg) γ N₀ κ R₁ loc := by
  refine ⟨base,?_⟩
  intro A α y f s o C h p k v e d
  have z := price_ok b room (a s) x v h p k e d
  have u := charged (R₁:=R₁) (s:=s) (d:=flips o f.saved.saved)
    (by have := b.space; omega) b.dimension.cover budget
  have t : potential cfg γ N₀ (price cfg alg α s o C (display y f)).val =
      potential cfg γ N₀ f := by
    apply Tail.value
    have r : (price cfg alg α s o C (display y f)).val.bank = f.bank := by
      simp only [price,display,install,bind_val,ref_val]
    rw [r]; exact p.ledger.account
  refine ⟨z.1,?_⟩
  dsimp only
  rw [t,add_comm]
  exact Nat.add_le_add_left (z.2.trans u) _

end
end FastLDMI.Tier.Tiny
