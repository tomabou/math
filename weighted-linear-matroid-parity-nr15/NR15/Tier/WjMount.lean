import NR15.Tier.WiMount
import NR15.Flag.GlassBasis
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Spin.Deferred Branched Branched.Rescan.Period
open NR15 NR15.Root NR15.Watch NR15.Flag
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {κ κ' : Replace.Packet F} {i j t : Fin n} {b e k o l r d : ℕ}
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
variable {w : Review.Data F} {solver : Sparse.Input F → Sparse.Stage F}
  {β : Spin.Structure (Fin n)} {G D₀ D₁ : Matrix (Fin n) (Fin n) F}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {O : Form F (Fin n → F)}
  {out : Raise.Done F} {file : Refill.File F} {z' : Cabinet F}

open NR15.Filtered
namespace Pinnacle

open Postorder.Split Postorder.Split.Pages Postorder.Split.Pages.Compressed
open Branched.UpperFile Contacts.Remap
variable {A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {K₁ : Form F (Fin n → F)}
    {Q : FamilyOut F (Fin n)}

open Spin.Fold

theorem denies {xs : List (Slip F (Fin n))} (a : Stack n κ xs) (b : Wide n κ)
    (e : k < κ.1) : Peel.check n (fetch κ k) ≠ true := by
  obtain ⟨ys,c,ws,rfl,rfl⟩ := split_at (show k < xs.length by rwa [← a.1])
  have s := peel_before a.2
  rw [Read,Nat.zero_add,has_note] at s
  let i : Fin n := ⟨_,Peel.inside s.1.2 le_rfl⟩
  intro h
  exact b _ e ⟨_,_,(Set.ext s.1.2.area).trans ((Peel.check_at s.1.2 (c:=i) rfl).mp h)⟩

theorem store_full {A : Type} (x : Mem A) (j : ℕ) : store x j (x j) = x := by
  funext i
  by_cases q : i = j
  · subst i;simp
  exact store_other _ _ q

theorem no_trim (v : Directory n d z) (b : Wide n (logbook z)) :
    Observed.stack n z = (logbook z,fun _ => (0,1,0),rawFees n z) := by
  rw [observed_eq,Actual.Gauge.trim,pack_unchanged (economy v.source v.traces)
    (intact_extract v.source.rapid)]
  obtain ⟨xs,h,_⟩ := v.traces
  let k := logbook z
  let p := rawFees n z
  have a : k.2.1.1 = n := v.raw.sound.width
  have g (j : ℕ) (l : j ≤ k.1) : Peel.walk n k p (Peel.marks n k) j =
      ((j,(n,k.2.1.2),k.2.2),fun _ => (0,1,0),p) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change Peel.action n (fetch k j) (Peel.marks n k j)
        (Peel.walk n k p (Peel.marks n k) j) = _
      rw [ih (le_of_lt l)]
      have e : Peel.marks n k j = Peel.advise n (fetch k j) := tab_in _ _ l
      rw [e,Peel.action,ite_eq_right (show (Peel.advise n (fetch k j)).1 ≠ true from denies h b l)]
      simp only [Reduce.put,fetch,store_full]
  change Peel.walk n k p (Peel.marks n k) k.1 = _
  rw [g _ le_rfl]
  exact Prod.ext (Prod.ext rfl (Prod.ext (Prod.ext a.symm rfl) rfl)) rfl

theorem Directory.actual (v : Directory n d z) (b : Wide n (logbook z)) :
    Release.report n d z = storedGuide n d z := by
  rw [Release.report,Release.parcel,no_trim v b]
  rfl

theorem Directory.indexed (v : Directory n d z) (b : Wide n (logbook z)) :
    Slice.Raw n (Branched.rowBits n d) (logbook z)
      (Release.report n d z).2.1 (Release.report n d z).2.2 := by
  rw [v.actual b];exact v.raw

end Pinnacle
end NR53.Repair.Actual.Middle.Veil
