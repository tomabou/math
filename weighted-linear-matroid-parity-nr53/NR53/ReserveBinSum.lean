import NR53.ReserveRankAction
import NR53.ReserveBinCharge

/-! The final reservation lists dominate all earlier query lengths. Scanning every bin charges each final degree only once. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ}

open Front
variable {d : Ids} {f : ℕ → ℕ}
open Matrix Skew Skew.Hubs Skew.Hubs.Delayed Classical
variable {U H : Type} [Fintype H] [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {M : Table F H (Fin n)}
  {L : Posted F (Fin n)} {σ : Fin n → ℕ}
  {p : Pane F} {q : Index} {u : Stick F} {z y : Fin n → F} {a b : Fin n}
variable {g₀ g₁ : H} {o : Log F} {d₀ : I → ℝ}
variable {r₀ r₁ : Dir} {x₀ : Data F} {h₀ : Header} {f₀ : ℕ → Prop}
variable {v w v₀ v₁ : Desk F H (Fin n)} {A B : Set (Fin n)} {P : Fin n → Prop}
variable {z₀ z₁ : Office F}
variable {d₁ d₂ d₃ : Ids} {N O : Table F H (Fin n)} {D₀ : Fin n → Prop}
variable {X₀ : Data F} {G : Posted F (Fin n)} {A₀ A₁ : Set (Fin n)}
  {Y₀ Y₁ : Mem Bool}
variable {B₀ : Bins} {a₀ a₁ a₂ : Agenda}
variable {c₀ : Reserve.Config F} {s₁ s₂ : Station F} {r₀ : ℕ}
variable {w₀ w₁ w₂ : Queue F} {p₀ : Policy F}
variable {r : Mem ℕ} {x₁ x₂ x₃ : Pin} {u₀ u₁ u₂ : Inbox} {e₀ : Reserve.Event}
  {f₁ : ℕ → Reserve.Event} {E₁ E₂ : Reserve.Event → Prop}
variable {s₀ s₁' s₂' : Shelf} {f₂ : ℕ → Bool} {t₂ : Bool}
variable {sₐ s_b : Sides} {cₐ c_b : Bool}
variable {y₀ y₁ y₂ : Foyer F}
variable {rₐ r_b r_c : Mem ℕ} {bₐ : Mem Bool}
variable {zₐ z_b z_c : Cursor F} {pₐ : Rulebook F}

def allowance (c : Rulebook F) (z : Cursor F) (d : Ids) :=
  startBill c z d + d.1 + 6*(d.1*(c.1.1.2.2.2+1)) + 1

def lightCost (c : Config F) (Y : Mem Bool) :=
  ∑ j ∈ range c.2.2.1, localCost c Y j

theorem allowance_le (e : RankAction pₐ d zₐ z_b t) (a : Ids) :
    allowance pₐ zₐ a ≤ allowance pₐ z_b a := by
  unfold allowance startBill NR53.Tape.expense
  refine Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right ?_ _) _) _
  exact sum_le_sum fun _ _ => Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add_right (e.incr _) _) _) _

theorem fees_total (q : More base zₐ.1.2.1.2 t) (p : Rulebook F)
    (n : ℕ) (l : p.1.1.2.2.1 = n) :
    ∑ j ∈ range n, queryCharge zₐ.1.2 p.1.1 p.2.2.1 j ≤
      t + n*(p.1.1.2.2.2+1) + 2*lightCost p.1.1 p.2.2.1 := by
  have b := q.total ((range n).image (fun i => i+1))
  rw [sum_image (fun _ _ _ _ h => Nat.succ.inj h)] at b
  have h : ∑ j ∈ range n, degree zₐ.1.2.1.2 (j+1) ≤ t := by
    simpa [degree,base,blank] using b
  simp only [queryCharge,queryFee,lightCost,l,sum_add_distrib,sum_const,card_range,
    smul_eq_mul,← Finset.mul_sum]
  rw [Nat.mul_add]
  omega

theorem allowance_sum (q : More base zₐ.1.2.1.2 t) (p : Rulebook F)
    (f : Mem ℕ) (l : p.1.1.2.2.1 = n) (K : ℕ) :
    ∑ j ∈ range K, allowance p zₐ (bins f n j) ≤
      t + 2*lightCost p.1.1 p.2.2.1 + 8*(n*(p.1.1.2.2.2+1)) + K := by
  have b := (bins_expense f n (range K) (queryCharge zₐ.1.2 p.1.1 p.2.2.1)).trans
    (fees_total q p n l)
  have h := bins_volume f n (range K)
  have a := Nat.mul_le_mul_right (p.1.1.2.2.2+1) h
  have m : n ≤ n*(p.1.1.2.2.2+1) := Nat.le_mul_of_pos_right n (Nat.succ_pos p.1.1.2.2.2)
  simp only [allowance,startBill,sum_add_distrib,sum_const,card_range,smul_eq_mul,
    ← Finset.mul_sum,← Finset.sum_mul,mul_one]
  omega

end NR53.Reserve
