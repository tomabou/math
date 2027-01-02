import NR15.Tier.WdMount
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Spin.Deferred Branched Branched.Rescan.Period
open NR15 NR15.Root NR15.Watch NR15.Flag
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {κ κ' : Replace.Packet F} {i j t : Fin n} {b e k o l d : ℕ}
  {z y : Cabinet F} {χ : Fin n → Bool} {p q π : Fin n → ℤ}
  {α : Spin.Structure (Fin n)} {γ : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f : Fin n → Fin n} {X : Set (Fin n)} {μ : Mem Bool}

open Phys.Bands

variable {T : ℕ} {δ r₀ : Fin n → ℕ}

open Spin.Deferred.Nested
variable {J K : Matrix (Fin n) (Fin n) F} {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {root : Fin n → Fin n}

open Branched.Reduce Branched.Reduce.Peel Branched.Rescan NR53.Repair.Actual.Forest

open NR53.Repair.Actual.Middle.Veil.Release
variable {m : Menu n} {τ : Account n} {φ g : Fin n → Fin n}
  {X₀ H₀ L : Set (Fin n)} {Y : Set (Fin n)} {side : Fin n → Bool}

variable {ν : Fin n → Prop} {χ' : Fin n → Bool}

variable {x : Tableau F}

open NR15.Cedar
variable {P' : FamilyOut F (Fin n)} {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' : Fin n → ℤ} {I : Set ℕ}

open NR15.Radius NR53.Branched.Refill NR53.Branched.Rescan.Renew
open NR15.Small.Screen.Dual.Terminal NR15.Small.Screen.Dual.Forecast.Sprint
variable {h W r₁ p₁ : ℕ} {Λ : Selection r₁} {a₀ : Layout p₁ Λ n} {V : Grid F}
  {C D : Matrix (Fin n) (Fin n) F} {labels mates : Mem ℕ} {inc : Mem ℤ}
  {b₀ : Review.Data F}


open Prefixes
variable {solver : Sparse.Input F → Sparse.Stage F}
  {β : Spin.Structure (Fin n)} {G D₀ D₁ : Matrix (Fin n) (Fin n) F}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {O : Form F (Fin n → F)}
  {out : Raise.Done F} {file : Refill.File F} {z' : Cabinet F}

open NR15.Filtered
namespace Pieces
variable {η : Replace.Packet F} {pin : Fin n → Fin n} {G₀ : Fin n → FamilyOut F (Fin n)}


theorem combine (g : Charted n η χ' z') (s : Canopy.Sorted n η) (m₀ : Cedar.Legal n η)
    (w : Patched n X y file q pin z') (p₀ : LocalFolio file β X root π q B J pin G₀)
    (region : Region X root f (currentPin n y))
    (u : Kept (orderTag n file.tape).Known true 0 β π q (tones n d) P B)
    (e : file.count = β.nodes)
    (q₀ : ∀ i ∈ X, file.table.2 i.val = π i)
    (cc : Wide n file.tape ∧ Cedar.Distinct n file.tape ∧ Pine.Condition n file ν)
    (a : Charted n κ χ z) (v : Fallen n z T y δ) (x : leafPrice n y = leafPrice n z)
    (b : Wide n κ) (l : Cedar.Distinct n κ)
    (c : Pine.Condition n (replica n (leafPrice n z) κ) ν) :
    Wide n η ∧ Cedar.Distinct n η ∧ Pine.Condition n (replica n (leafPrice n z') η) ν := by
  have h := (Needles.straight (raw_kept u id) (raw_ripe β) (e.trans (raw_nodes _).symm)).1
  have j := displayed_tape (z:=z') h
  apply unite m₀ s
  intro k t
  have y₀ := g.tape.pivot _ t
  by_cases y₁ : Old.pin n η k ∈ X
  · have k₀ := zone_of_tape u e
    rw [p₀.zone] at k₀
    have s₀ := (PatchedIn.active w p₀ region g k₀).band j g
    exact s₀.claim h g t y₀ y₁ cc.1 cc.2.1 rfl cc.2.2
      (fun i z => (q₀ i z).trans (w.active_fee p₀ z).symm) m₀ s
  have s₀ := (PatchedIn.passive w p₀ region g a v).band a g
  refine s₀.claim a.tape g t y₀ y₁ b l rfl c (fun i p => ?_) m₀ s
  rw [w.off_fee p,x]
  exact dite_eq_left (Fin.isLt i)

open NR15.Small.Screen.Dual.Forecast.Sprint

variable {y₀ : Refill.File F} {W₀ : ℕ} {w : Review.Data F}

theorem assembled (u : Service solver w a₀ α β p q A₀ B G D₁ O)
    (r : Supply w a₀ α C p A₀) (c : Canonical w n W₀)
    (iss : Uncut.Issuer F) (h : HotSolves solver) (b : Review.allWarm w α)
    (g : Charted n η χ' z') (s : Canopy.Sorted n η) (m₀ : Cedar.Legal n η)
    (i : Patched n X y file q pin z')
    (p₀ : LocalFolio file β X root (finalPrices solver w n) q B J pin G₀)
    (region : Region X root f (currentPin n y))
    (v₀ : file = ledger n w.file.rows labels (jobOut solver w))
    (a : Charted n κ χ z) (v : Fallen n z T y δ) (x : leafPrice n y = leafPrice n z)
    (w₀ : Wide n κ) (l : Cedar.Distinct n κ)
    (t : Pine.Condition n (replica n (leafPrice n z) κ) ν) :
    Wide n η ∧ Cedar.Distinct n η ∧ Pine.Condition n (replica n (leafPrice n z') η) ν := by
  subst file
  obtain ⟨_,z⟩ := u.joined.kept
  exact combine g s m₀ i p₀ region z u.joined.count (fun _ _ => rfl)
    (u.tiled r c iss h b labels) a v x w₀ l t

end Pieces
end NR53.Repair.Actual.Middle.Veil
