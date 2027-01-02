import NR15.Tier.WbMount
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


theorem PatchedIn.passive (w : Patched n X y file q pin z')
    (s : LocalFolio file β X root π q B J pin G₀)
    (r : Region X root f (currentPin n y)) (u : Charted n η χ z')
    (a : Charted n κ χ' z) (v : Fallen n z T y δ) :
    RegionMap n κ η z z' Xᶜ δ := by
  refine ⟨fun i _ => v.bound i,?_,?_,?_,?_,?_,?_⟩
  · intro i x
    exact (congrArg (fun t : Pile F => t.2.1) (w.other i x).2.2).trans (v.height i)
  · intro i x k
    have p := (w.other i x).1.trans (v.clear i).symm
    exact (labels_of (w.other i x).2.2 p k).trans (v.names _ _)
  · intro i x k
    exact (congrArg (fun t => lengthAt t k) (w.other i x).2.2).trans (v.duration i k)
  · intro i x
    rw [(w.other i x).2.2,v.back]
  · intro k h i x m l j t
    have b := v.retained a h x t l
    exact ⟨b.1,fun g => m ((r.groups i).mpr (b.2.symm ▸ (r.groups j).mp g))⟩
  intro k h i x m j t
  have g : j ∈ Xᶜ := mt (pure w s r u h x t).mpr m
  have b := same_top u h w.proper x t
  rw [w.off_pin m,w.off_pin g] at b
  exact ⟨v.synchronized b,g⟩

structure Band (n : ℕ) [NeZero n] (κ η : Replace.Packet F) (X : Set (Fin n)) : Prop where
  pure : ∀ k < η.1, ∀ i ∈ Old.area n η k, i ∈ X → Old.area n η k ⊆ X
  source : ∀ k < η.1, ∀ i ∈ Old.area n η k, i ∈ X → ∃ l, Mount n κ η l k

theorem RegionMap.band (v : RegionMap n κ η z y X δ) (a : Charted n κ χ z)
    (s : Charted n η χ' y) : Band n κ η X :=
  ⟨fun k h i x g _ t => (v.rises k h i x g _ t).2,
    fun _ b _ c x => v.recover a s b c x⟩

theorem Band.echo (v : Band n κ η X) (a : Match.Straight n χ κ)
    (s : Charted n η χ' y) (q : Mount n κ η k o)
    (h : Old.area n η o ⊆ X) : Pine.Echo n κ η (Old.area n κ k) k o := by
  intro i x
  apply Eq.symm
  apply code_prefix (Nat.succ.inj (q.rank _ x))
  rw [q.zone] at x
  intro l d t
  obtain ⟨r,b⟩ := v.source _ (d.trans q.new) _ t (h x)
  exact ⟨r,(Prefixes.paired s a (Prefixes.back b)).symm,b.rank _ (by rwa [b.zone])⟩

end Pieces
end NR53.Repair.Actual.Middle.Veil
