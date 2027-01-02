import NR15.Tier.RaEngine
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Spur
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l b t r a d o i₀ j₀ q c u v : ℕ} [NeZero n]
  {i j : Fin n} {x : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {N H Q : ℕ} {m : Mem Bool} {Z : List (Fin n)}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

local notation "Γ" => orderTag n κ
local notation "zone" => Old.area n κ
local notation "tip" => Old.pin n κ

variable {Y : Grid F} {m₁ : ℕ} {e : Bool} {f : ℕ → Fin n} {y₀ : Shear.Chart F}
  {g : ℕ → ℕ} {w : ℕ → ℤ} {value : ℕ → Fin n → ℤ}


def clockAt (n : ℕ) (κ : Replace.Packet F) (value : ℕ → Fin n → ℤ)
    (g : ℕ → ℕ) (d : ℕ) (off : ℕ → ℤ) (t : ℕ) (i : Fin n) : ℤ :=
  if h : t < d then
    if (orderTag n κ).zone (g t) i then value (g t) i + off (g t)
    else clockAt n κ value g d off (t+1) i
  else value (g (d-1)) i + off (g (d-1))
termination_by d-t

local notation "δ₀" => clockAt n κ value g d w

theorem started (r : t < d) (a : (Γ).zone (g t) i) :
    (δ₀) t i = value (g t) i + w (g t) := by
  rw [clockAt,dite_eq_left r,ite_eq_left a]

namespace Window
variable (p : Window n κ value)
include p

theorem tick (z : Rope (Γ) g d w) (r : t < d)
    (a : ((Γ).flags (g t)).1 ≠ ((Γ).axes i).val) :
    (δ₀) (t+1) i = (δ₀) t i := by
  by_cases b : (Γ).zone (g t) i
  · rw [started r b]
    by_cases c : t+1 < d
    · obtain ⟨u,v⟩ := p.forward _ _ (z.adj t c) _ b a
      rw [started c u,v,z.wait t c]
      omega
    rw [clockAt,dite_eq_right c,show d-1=t by omega]
  conv => rhs; rw [clockAt,dite_eq_left r,ite_eq_right b]

theorem active (z : Rope (Γ) g d w) (r : t < d) (a : (Γ).col (g t) i ≠ 0) :
    Shear.hit (band (Γ) w (g t)) ((δ₀) t i) := by
  obtain ⟨b,u,v⟩ := p.hit _ (z.ok t r) _ a
  rw [started r b]
  apply Bool.and_eq_true_iff.mpr
  unfold band
  constructor <;> apply decide_eq_true <;> dsimp <;> omega

theorem loose (z : Oriented (Γ) g w y₀ e f) :
    Shear.Loose y₀ (fun t i =>
      clockAt n κ value g (Shear.len y₀) w (clock e (Shear.len y₀) t) (f i)) := by
  have s : ∀ t < Shear.len y₀, ∀ i < Shear.size y₀, Shear.tip y₀ t ≠ i →
      clockAt n κ value g (Shear.len y₀) w (pos e (Shear.len y₀) t+1) (f i) =
      clockAt n κ value g (Shear.len y₀) w (pos e (Shear.len y₀) t) (f i) :=
    fun t a i b y => p.tick z.rope (pos_lt _ a) (fun e => y (z.pivot t a i b e))
  constructor
  · intro t a i b y
    have v := s t a i b y
    cases e
    · exact v
    · change clockAt n κ value g _ w (Shear.len y₀-(t+1)) _ =
        clockAt n κ value g _ w (Shear.len y₀-t) _
      rw [show Shear.len y₀-t = Shear.len y₀-(t+1)+1 by omega]
      exact v.symm
  · intro t a i b y
    have v := p.active z.rope (pos_lt e a) (z.support t a i b y)
    rw [z.same t a]
    have u := s t a i b (fun r => y (r ▸ z.diag _ a))
    cases e
    · exact v
    · rw [show clock true (Shear.len y₀) t = pos true (Shear.len y₀) t+1 by
        simp [clock,pos]; omega,u]
      exact v

theorem fits (z : Oriented (Γ) g w y₀ e f)
    (e : 0 < Shear.limit y₀) (a : Shear.len y₀ ≤ Shear.limit y₀)
    (w₀ : min (Shear.cols y₀) (Shear.size y₀) ≤ Shear.limit y₀ * Shear.limit y₀)
    (b : Shear.cols y₀ ≤ N) (r : Shear.size y₀ ≤ N) :
    Shear.Fits y₀ N 4 (surcharge (Γ) (slots g (Shear.len y₀)) w) :=
  ⟨z.toRegular,⟨_,p.loose z⟩,z.depth,e,a,w₀,b,r⟩

end Window
end NR15.Spur

