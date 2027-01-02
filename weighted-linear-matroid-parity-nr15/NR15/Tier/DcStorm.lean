import NR15.Tier.DbStorm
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

open Spin.Deferred.Nested.Cut
variable {N H R R' t₀ b₁ P₀ : ℕ} {η : Replace.Packet F} {G₀ : Fin n → FamilyOut F (Fin n)}
    {pin : Fin n → Fin n}



open Express
variable {c : Upper (Fin n)} {mask : Set (Fin n) → Bool → Prop}

def skip (N H b : ℕ) (χ : Fin n → Bool) (c : Upper (Fin n)) (L : Set (Fin n)) :=
  mass (Slice.sort N H b) χ L ≤ N*b ∧ Disjoint L c.hidden

theorem inherit_amount (a : Charted n η χ y)
    (t : Pieces.Band n κ η Xᶜ)
    (r : ∀ k < η.1, ∀ i ∈ Old.area n η k, i ∈ X →
      ¬mask (Old.area n η k) (χ (Old.pin n η k))) :
    amount n η χ mask i ≤ amount n κ χ mask i := by
  have q (k : ℕ) (h : k ∈ (range η.1).filter fun k =>
      i ∈ Old.area n η k ∧ mask (Old.area n η k) (χ (Old.pin n η k))) :
      ∃ l, Mount n κ η l k := by
    obtain ⟨g,v,j⟩ := mem_filter.mp h
    exact t.source _ (mem_range.mp g) _ v (fun x => r _ (mem_range.mp g) _ v x j)
  choose! g v using q
  unfold Express.amount
  rw [← sum_filter,← sum_filter]
  apply Finset.sum_le_sum_of_injOn g
  · intro k h l e y
    exact (v k h).unique a (y.symm ▸ v l e)
  · apply image_subset_iff.mpr
    intro k h
    have m := v k h
    refine mem_filter.mpr ⟨mem_range.mpr m.old,?_⟩
    rw [m.zone,m.tip]
    exact (mem_filter.mp h).2
  · intro k h
    exact (v k h).time.symm.le
  exact fun _ _ _ => Nat.zero_le _

theorem inherited_amount
    (a : Charted n κ χ z) (t : Charted n η χ z')
    (v : Fallen n z T y δ) (w : Patched n X y file q pin z')
    (s : LocalFolio file β X root π q B J pin G₀) (r : Region X root f (currentPin n y))
    (b₀ : Contained (currentPin n y) β) (l : Shallow N H b χ X y)
    (x : X ⊆ outside c) (m : ∀ L j, skip N H b χ c L → ¬mask L j) :
    amount n η χ mask i ≤ amount n κ χ mask i := by
  have v₀ := (Pieces.PatchedIn.passive w s r t a v).band a t
  apply inherit_amount t v₀
  intro k h i u g
  have sub : Old.area n η k ⊆ {j | currentPin n y j = currentPin n y i} :=
    fun j d => w.follows s r b₀ (Pieces.same_top t h w.proper d u)
  apply m
  constructor
  · refine le_trans ?_ (l i g)
    apply sum_le_sum
    intro j _
    by_cases e : j ∈ Old.area n η k
    · rw [ite_eq_left (sub e),ite_eq_left e]
    rw [ite_eq_right e]
    exact Nat.zero_le _
  refine Set.disjoint_left.mpr fun j e => (x ?_).2
  have c : currentPin n y j = currentPin n y i := sub e
  exact (r.groups j).mpr (c.symm ▸ (r.groups i).mp g)
end Pinnacle
end NR53.Repair.Actual.Middle.Veil
