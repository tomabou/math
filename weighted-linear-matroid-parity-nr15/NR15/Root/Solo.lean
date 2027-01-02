import NR15.Root.Compete

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Index
open NR53 NR15.DP NR15.Run Finset Flag.Symbol

variable {F : Type} [Field F] [DecidableEq F] {M N X Y D S T V : Finset ℕ}
  {i j k l n p q h : ℕ} {u v w : ℕ → ℕ} {a b d : Clan}

variable {g : Door} {W : Window}

variable  {book : Book} {c : ℕ} 


variable {α β γ : World} {Z Z' : Finset ℕ} {r : Bag} {o : Info} {f : Vault}

variable {σ : Schema} {y y₁ y₂ : Device F} {a₀ b₀ : Col F} {ρ : F} {δ : Bool}

variable {A : Columns F} {links : Mem ℕ} {mark : DNS.Book} {P Q : Finset ℕ}

open Flag.Symbol.Sheet
variable {x x₀ x₁ x₂ : Sheet F} {L M₀ H₀ : Log F} {t : Tag F} {e : Hint F}

variable {r₀ r₁ r₂ : Stock F}

variable {z : Twins F} {pred : ℕ → Prop} {out : ℕ → Finset ℕ}

variable {voice : Voice F} {u₀ u₁ u₂ : Plot F}

variable {stack : Stack} {cmd : Op}

variable {c₀ c₁ c₂ : Core F} {b₀' b₁ b₂ : ℕ}

variable {a₁ a₂ m m₁ m₂ d₀ d₁ d₂ b₃ : ℕ} {book₀ book₁ : DNS.Book} {u₃ : Plot F}

variable {mask : Mem Bool} {v₀ : ℕ}

variable (p₀ : Active n X D σ h x α c₀ c) (m₀ : Shown D x mask)
include p₀ m₀

theorem Active.removed (q : i ∈ D) (r : Orders i j a₁ a₂) (e : i ∉ x.live) :
    Replied n mask X D σ h x a₁ a₂ x [] α c₀ c := by
  have z : c₀.2.1.1.2 i = true := (p₀.room.1.mask _ q).mpr e
  have h' : Index.ordinary (vs n mask a₁ a₂ c₀) = false ∧ raw (vs n mask a₁ a₂ c₀) = false := by
    cases d : mask j <;> rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [Index.ordinary,vs,raw,prepared,m₀.dark _ q,z,d]
  apply p₀.idle
  exact Job.branch_false h'.1 (Job.branch_false h'.2 (trivial _ _ (rate_pos ..)))

theorem Active.only (q : i ∈ D) (r : Orders i j a₁ a₂) (e : j ∈ D) :
    Replied n mask X D σ h x a₁ a₂ x [] α c₀ c := by
  have h' : Index.ordinary (vs n mask a₁ a₂ c₀) = false ∧ raw (vs n mask a₁ a₂ c₀) = false := by
    rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [Index.ordinary,vs,raw,prepared,m₀.dark _ q,m₀.dark _ e]
  apply p₀.idle
  exact Job.branch_false h'.1 (Job.branch_false h'.2 (trivial _ _ (rate_pos ..)))

theorem Active.fired (q : i ∈ D) (r : Orders i j a₁ a₂) (e : i ∈ x.live)
    (v : j ∈ x.named) (w : Hot X D σ (x.cols j)) (z : Chain X x.cols (x.cols j) P) :
    Replied n mask X D σ h x a₁ a₂ (x.shrink (x.live.erase i)) (fired F i P) α c₀ c := by
  have e' : c₀.2.1.1.2 i = false := Bool.eq_false_iff.mpr fun t =>
    (p₀.room.1.mask _ q).mp t e
  have h' : Index.ordinary (vs n mask a₁ a₂ c₀) = false ∧ raw (vs n mask a₁ a₂ c₀) = true ∧
      prepared (vs n mask a₁ a₂ c₀) = (i,j) := by
    rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [Index.ordinary,vs,raw,prepared,m₀.dark _ q,e',m₀.clear _ v]
  obtain ⟨u,b,t⟩ := shot_ok h'.2.2 p₀ v w z
  refine ⟨_,_,_,_,.refl _,Job.branch_false h'.1 (Job.branch_true h'.2.1 b),
    p₀.shrink (.refl _) (erase_subset ..) (p₀.room.kill i) u,t,?_⟩
  rw [add_comm (rate h σ)]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (card_le_card (erase_subset ..)) _)) _) _) _

theorem Active.reply (g : Good X x)
    (t : Test X D x i j x₁ L)
    (s : i ∈ x.named → j ∈ x.named → x.link i ≠ x.link j → Sleep X D σ h n x i j x₁ L)
    (w : Warm X D σ x i) (z : Warm X D σ x j)
    (max : x₁.free ≤ n) (r : Orders i j a₁ a₂) :
    Replied n mask X D σ h x a₁ a₂ x₁ L α c₀ c := by
  induction t with
  | swap t ih => exact ih (fun a b d => sleep_flip (s b a d.symm)) z w max r.flip
  | same q o e => exact p₀.same m₀ q o r e
  | call a b e c f =>
    exact p₀.race m₀ a b r e g (.call g a b c) (w a) (z b) max (s a b e)
  | fired q e v t => exact p₀.fired m₀ q r e v (z v).1 t
  | removed q e => exact p₀.removed m₀ q r e
  | only q e => exact p₀.only m₀ q r e

end NR15.Root.Index
