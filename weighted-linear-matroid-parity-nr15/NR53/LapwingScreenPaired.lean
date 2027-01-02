import NR53.LapwingScreenNames
import NR53.GrebePriceKeys

/-! The real and virtual cases for the address array read by the compressed search. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Module Skew Skew.Hubs Front Phys Wedge Wedge.Recover Wedge.Spin
open Phys.Reader Phys.Reader.Collect Phys.Roll Spin.Deferred
open scoped Classical
variable {F E G U : Type} [Field F] [DecidableEq F] [DecidableEq E]
  {n m t e : ℕ} {L M S T : Set (Fin n)} {j i k : Fin n}
  {s p π : Fin n → ℤ} {J K : Finset E}
  {A A' : Tagged F (Fin n) (Fin (m+n))} {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
  {P P' : FamilyOut F (Fin n)} {B : Plate F n}
  {a root : Fin n → Fin n} {α β : Spin.Structure (Fin n)} {γ : Fin n → Bool}
  {c : Stock F} {t₁ : Palette n m} {u g : Fin n → Pile F}
  {C D : Matrix (Fin n) (Fin n) F} {f f' : Fin n → Fin n → F}
  {z : Layer F} {b₀ b₁ b₂ : Replace.Packet F}
  {X Y : Upper (Fin n)}
local notation "V" => Fin n → F
local notation "W" => Ext F (Fin n → F)
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {x y : Ext F (Fin n → F)}
    {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
variable {w : Casting n m}
open Spin.Fold Spin.Deferred.Mixed
variable {μ : Fin n → Fin n} {xs ys : List (Slip F (Fin n))} {π' : Fin n → ℤ}
  {κ κ' : Replace.Packet F} {fees : Mem ℤ} {M : Mem (Pile F)}

open Repair Actual.Gauge
variable {R : Reduce.Peel.State F} {mp : Mem (ℕ × F × F)}
open Spin.Deferred.Ledger UpperFile
variable {d h : ℕ} {S₀ : Selection d}
  {τ : Reprice.Task (Ordinary.Name m S₀) n}
  {costs : Fin m → ℤ} {J₀ : Selection m} {L₀ : Prices d h}

open Packing Recovery Phys.Bands.Level Tables
variable {V₀ : Type} [Fintype V₀] [DecidableEq V₀]
  {B₀ : Base V₀ n} {depth : V₀ → ℕ} {H₀ r₀ D₀ : ℕ} {x₀ : Cabinet F}
  {stack : IndexStack F} {R₀ : Region} {ν : V₀ → R₀.H}
  {P₀ : V₀ → Tagged F (Fin n) (Fin m)} {C₀ : Matrix (Fin n) (Fin n) F}
  {τ₀ : Fin n → Fin m → Prop} {s₀ : Fin n → ℤ} {g₀ : V₀}

open Repair.Actual Repair.Actual.Observed Phys.Reader.Collect.Splitter
variable {K₀ : Mat F d m} {b : Addr} {u₀ : Mem ℕ} {shape : Fin n → Spin.Structure (Fin n)}
  {span₀ : Fin n → ℕ} {y₀ : Cabinet F}

theorem Projection.paired_roots (q : Verified x₀ C₀ (Recording.label τ) s₀)
    (z : r₀ ≤ n) (m₀ : Projection.Match n c (tables n r₀ D₀ H₀ x₀))
    (inv : Projection.Inverse x₀ C₀ (Recording.label τ) r₀ D₀ H₀ f)
    (keys : currentPin n x₀ = a)
    (v : Phys.View C₀ (Recording.label τ) (piles n x₀) a D f') :
    let y := trimmed n (tables n r₀ D₀ H₀ x₀) x₀
    PairedRoots τ c (Bottom.readPin n y a) := by
  have t := Projection.forest q z (Projection.label_fixed τ) inv keys v
  refine ⟨?_,?_,?_⟩
  · intro i j h
    rw [m₀.flags,m₀.flags,pair_virtual q z h D₀ H₀]
  · intro i _ j e
    apply (Bottom.fibre t j i).mpr
    by_cases h : inVirtual (tables n r₀ D₀ H₀ x₀) i.val = true
    · obtain ⟨k,d,b,r⟩ := (in_virtual q z).mp h
      rw [Projection.gather q z b r,Projection.gather q z b (q.closed r e.symm)]
    exact (Projection.single q z (Projection.label_fixed τ) h).mpr e
  intro i _ e
  rw [m₀.flags] at e
  exact (Projection.single q z (Projection.label_fixed τ) e).mp
    ((Bottom.fibre t _ _).mp (Bottom.fixed t i))

end NR53.Branched.Rescan.Period
