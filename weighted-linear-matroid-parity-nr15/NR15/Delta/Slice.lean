import NR15.Shore.Advance
import NR15.Tier.YaMerge
import NR15.Tier.JdGate
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High.Logbook

open NR53 NR15 Finset
open scoped Classical
open NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar
variable {F : Type} [Field F] [DecidableEq F] {n k l a b t s : ℕ}
  {i j : Fin n} {f g : Replace.Packet F}
  {p q : Pile F} {x y : Cabinet F}
local notation "P" => Old.area n f

open NR53.Phys.Bands
local notation "U" => Prod.fst f

local notation "Q" => Old.area n g
local notation "V" => Prod.fst g
open NR53.Repair.Actual.Middle NR53.Branched.Rescan.Renew NR53.Wedge
variable {d r m : ℕ} {out : Raise.Done F} {labels : Mem ℕ} {v₀ : Grid F}
  {α : Spin.Structure (Fin n)} {π σ χ : Fin n → ℤ} {B : FamilyOut F (Fin n)}
  {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {θ : Bool}

open NR53.Wedge.Spin NR53.Wedge.Spin.Fold
variable {cap : Fin n → ℕ} {f' : Replace.Packet F} {μ : Fin n → Prop} {X Y : Refill.File F}

open NR53.Phys.Reader NR53.Repair.Actual.Forest
variable [NeZero n] {z : Cabinet F} {D : Tableau F} {r₀ p₀ h₀ : ℕ}
  {J : Selection p₀} {S : Selection r₀} {T : Mat F r₀ p₀}
  {τ : Reprice.Task (Ordinary.Name p₀ S) n} {c : Fin p₀ → ℤ}
  {L : Prices r₀ h₀} {l₀ : Ordinary.Answer} {v : Addr}


open NR53.Wedge.Spin.Fold NR53.Branched.Reduce.Peel NR53.Repair
variable {mp : Mem (ℕ × F × F)} {μ₀ : Fin n → Fin n} {xs : List (Slip F (Fin n))}
  {Z : Matrix (Fin n) (Fin n) F}

open NR53.Skew NR15.Filtered
variable {I J₀ : ℕ → Prop}


def inside (f : Replace.Packet F) (μ : Fin n → Prop) (cap : Fin n → ℕ) (k : ℕ) :=
  k ∈ region f cap 3 ∧ ¬ Reel.flagged f μ k

def outside (f : Replace.Packet F) (μ : Fin n → Prop) (cap : Fin n → ℕ) (k : ℕ) :=
  k ∉ region f cap 3 ∧ ¬ Reel.flagged f μ k

def productAt (n : ℕ) [NeZero n] (f : Replace.Packet F) (I : ℕ → Prop) :=
  Filtered.chain (Reel.step n f) I f.1

theorem flagged_comm (u : Reel.Orderly n f) (k₀ : k < U) (a : ¬ Reel.flagged f μ k)
    (e : l < k) (v : Reel.flagged f μ l) :
    Commute (Reel.step n f k) (Reel.step n f l) := by
  apply (u.localAt _ k₀).comm (u.localAt _ (e.trans k₀))
  exact (u.monotone _ _ e k₀).resolve_left (fun m => by
    obtain ⟨i,h,b⟩ := v
    exact a ⟨i,m h,b⟩)

def Uniform (f : Replace.Packet F) (cap : Fin n → ℕ) :=
  ∀ ⦃k⦄, k < f.1 → ∀ i ∈ Old.area n f k, count f i k + 3 ≤ cap i →
    k ∈ region f cap 3

theorem group_comm (u : Reel.Orderly n f) (x : Uniform f cap)
    (b : k ∈ region f cap 3) (e : l < k) (p : l ∉ region f cap 3) :
    Commute (Reel.step n f k) (Reel.step n f l) := by
  apply (u.localAt _ b.1).comm (u.localAt _ (e.trans b.1))
  apply Set.disjoint_left.mpr
  intro i r s
  exact p (x (e.trans b.1) i s ((Nat.add_le_add_right (mono _ _ e.le) _).trans (b.2 i r)))

theorem split_at_region (u : Reel.Orderly n f) (x : Uniform f cap) (μ : Fin n → Prop) :
    Reel.full n f 0 U =
      productAt n f (inside f μ cap) * (productAt n f (outside f μ cap) * Shoal.charged f μ) := by
  have a : Reel.full n f 0 U = chain (Reel.step n f) (fun _ => True) U := by
    simp only [Reel.full,Nat.zero_add]
  rw [a,Filtered.split _ (inside f μ cap) (fun k h z l b q => by
    by_cases e : Reel.flagged f μ l
    · exact flagged_comm u h z.2 b e
    exact group_comm u x z.1 b (fun m => q ⟨m,e⟩))]
  rw [Filtered.partition _ (fun k => ¬ inside f μ cap k) (Reel.flagged f μ)
    (fun _ h _ z _ b => flagged_comm u h z b) (fun _ _ e w => w.2 e)]
  have z : Shoal.charged f μ = chain (Reel.step n f) (Reel.flagged f μ) U := by
    simp only [Shoal.charged,Reel.marked,Nat.zero_add]
  rw [z]
  refine congrArg (_ * ·) (congrArg (· * _) ?_)
  apply Filtered.same
  intro k _
  simp [inside,outside]
  tauto


end NR15.Root.High.Logbook
