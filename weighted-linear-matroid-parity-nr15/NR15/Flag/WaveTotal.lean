import NR15.Flag.WaveAffine

/-! Dimension-only envelope for the full pass. Values of a
solver and even the lengths of the individual feeds are absent. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {s : Fin N → ℤ} {m : ℕ}
open NR53.Phys.Bands
variable {x : Cabinet F} {g t : ℕ} {i j : Fin N}



open NR53.Packing NR15.Tier NR15.Run
variable [DecidableEq F] {M : Fold.Panel F} {y : Publication F N (Fin m)}
    {d : Ledger F N (Fin m)}



variable {a : Fold.Slot x} {b₀ : Level.Sound N x}
open NR15.Tier

variable {Z Z' : TagTree.Array} {n n' v v' : ℕ} {u : Card} {θ : d.Slot → Fin N}
    (light : Paint x s)
    (leaves : Identifies M Z m)
    (room : max N m ≤ n)

namespace Bottom

open NR15.Tier.Fold
namespace Pass
variable {L ℓ t₀ j₀ k₀ : ℕ} {e : Fin L ≃ Fold.Bucket b₀ ℓ}
    {i₀ j₁ : Fin L}
    {ξ ξ' : Fold.Slot x → BasisAt F N} {γ γ' : Fold.Slot x → TagAt N}
    {ψ : BasisAt F N} {P₀ : Bundle.Packet} {o₁ : Outlet F} {W : Mem Card}

variable {G G' : Archive F}
    (z₀ : Schedule b₀ M ℓ e)
    (run : Running b₀ M e y s n G ξ γ ψ t)
    (ext : Extends e t G ξ γ G' ξ' γ')


variable {u₁ : Bool}
open Bundle

variable {u₂ : Bool} {φ : ℕ → Dual F (Fin N → F)}
    {Y Y' : Mem F}

namespace Wave
variable {Q : Feed F} {Φ : Duo (Forms F N)} {V : Duo (Grid F)}
    {δ : ℝ} {j₂ j₃ : ℕ}

variable {a₀ b₁ c₁ d₁ : ℕ}
    (p : Population b₀ M e n Q ψ Φ) (pos : 0 < δ)


def requests (N R : ℕ) (u : Bool) := if u then 4*N else R+quota R
def bounded (Q : Feed F) (N R : ℕ) := ∀ u, (bank Q u).1 ≤ requests N R u
def total (δ : ℝ) (N R : ℕ) (u : Bool) :=
  basis δ N R u * ((requests N R u:ℝ)+(quota R:ℝ))
def paidSlots (δ : ℝ) (N R : ℕ) :=
  linear δ N R (quota R) R N + total δ N R false + total δ N R true
def overhead (δ : ℝ) (N R : ℕ) :=
  basis δ N R false + (requests N R false:ℝ) +
  (basis δ N R true + (requests N R true:ℝ)) + (3*(N:ℝ)+1)
def bill (δ : ℝ) (N R : ℕ) :=
  ((logFactor (quota R):ℝ)+2)*paidSlots δ N R +
    (4*((quota R:ℝ)+2))*overhead δ N R

theorem depth (L : ℕ) : L ≤ 2^(logFactor L+1) :=
  (Nat.le_add_right L 2).trans (Nat.lt_pow_succ_log_self Nat.one_lt_two _).le

theorem depth_cap (e : Fin L ≃ Bucket b₀ ℓ) :
    (2:ℝ)^(logFactor L+1+1)-1 ≤ 4*((quota (Level.count x):ℝ)+2) := by
  have p : 2^logFactor L ≤ quota (Level.count x)+2 :=
    (Nat.pow_log_le_self _ (by omega : L+2 ≠ 0)).trans (Nat.add_le_add_right (length_cap e) _)
  have q : (2:ℝ)^logFactor L ≤ (quota (Level.count x):ℝ)+2 := by exact_mod_cast p
  rw [pow_succ,pow_succ]
  linarith only [q]

variable (bounds : bounded Q N (Level.count x))
include pos bounds

theorem total_tariff (e : Fin L ≃ Bucket b₀ ℓ) (u : Bool) :
    tariff δ b₀ Q u 0 L ≤ total δ N (Level.count x) u := by
  rw [tariff,Nat.sub_zero]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (Nat.cast_le.mpr ((bound _ _ _).trans (bounds u))) (Nat.cast_le.mpr (length_cap e)))
      (basis_pos pos _ _ _)

theorem charges :
    weight δ e Q 0 L ≤ paidSlots δ N (Level.count x) :=
  add_le_add (add_le_add (all_fares pos e) (total_tariff pos bounds e false))
    (total_tariff pos bounds e true)

theorem ceiling :
    toll δ e Q 0 L (logFactor L+1) ≤ bill δ N (Level.count x) := by
  have u : reserve δ b₀ Q ≤ overhead δ N (Level.count x) := by
    unfold reserve overhead fixedPart
    gcongr <;> apply bounds
  have h : 0 ≤ reserve δ b₀ Q := by
    have l := basis_pos pos N (Level.count x) false
    have w := basis_pos pos N (Level.count x) true
    unfold reserve fixedPart
    positivity
  have y := charges (e:=e) pos bounds
  have m := depth_cap e
  have k := Nat.cast_le (α:=ℝ) |>.mpr (logFactor_mono (length_cap e))
  unfold toll bill
  have b := weight_pos pos e Q 0 L
  refine add_le_add ?_ ((mul_le_mul_of_nonneg_right m h).trans
    (mul_le_mul_of_nonneg_left u (by positivity)))
  exact mul_le_mul (by push_cast; linarith only [k]) y b (by positivity)

end Wave
end Pass
end Bottom
end NR15.Flag.Ordered
