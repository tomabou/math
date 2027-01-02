import NR15.Tier.WjMount
import NR15.Flag.GlassBasis
import NR15.Flag.RailGrant
import NR15.Flag.RefitRise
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


theorem Directory.scatter (v : Directory n d z) (b : Wide n (logbook z))
    (s : Rail.Scale n d P₀ N H R b₁ t₀ T) (r : Release.Room n d N H z)
    (u : Slice.Depth n (logbook z) (Weave.marked N H b₁ (rowBits n d) (logbook z)) t₀) :
    Refit.Scatter n d N H R (4*(b₁+1)+5+t₀) z := by
  have a : Release.Verified n d (Observed.stack n z).1 (Observed.stack n z).2.2
      (Uncut.thin z).2 (Roll.depth (Roll.layer z)) := by rw [no_trim v b];exact v.license
  have t : Reduce.Peel.Trace n (logbook z) (Observed.stack n z).1 := by
    rw [no_trim v b];exact v.traces
  refine ⟨v.source,r,a,s.wide,s.rank,s.large,short_enough v.source t,?_⟩
  intro l
  have g := s.height l
  have h := Refit.stature (by have := r.width;omega : 0 < N) u
  refine ⟨v.source,r,a,r.allow v.source t a.valid ?_ (by omega)⟩
  rw [no_trim v b]
  exact h

def Shallow (N H b : ℕ) (χ : Fin n → Bool) (X : Set (Fin n)) (z : Cabinet F) :=
  ∀ i ∈ X, mass (Slice.sort N H b) χ {j | currentPin n z j = currentPin n z i} ≤ N*b

theorem Shallow.excludes
    (r : Shallow N H b χ X z)
    (sub : ∀ i j, currentPin n y i = currentPin n y j → currentPin n z i = currentPin n z j)
    (a : Charted n η χ y) (v : Proper n y) (h : k < η.1)
    (c : i ∈ Old.area n η k) (s : i ∈ X)
    (f : b < b₁) : ¬ Weave.marked N H b₁ χ η k := by
  have m : mass (Slice.sort N H b) χ (Old.area n η k) ≤ N*b := by
    refine le_trans ?_ (r i s)
    apply sum_le_sum
    intro j _
    by_cases g : j ∈ Old.area n η k
    · have w : j ∈ {j | currentPin n z j = currentPin n z i} :=
        sub j i (Pieces.same_top a h v g c)
      rw [ite_eq_left w,ite_eq_left g]
    rw [ite_eq_right g]
    exact Nat.zero_le _
  intro e
  apply (Weave.smaller (a:=b) (show (↑(N*(b+1)):ℤ) <
    Weave.sizeAt N H χ (Old.area n η k) (Old.pin n η k) from
      lt_of_le_of_lt (Int.ofNat_le.mpr (Nat.mul_le_mul_left N f)) e)).not_ge
  exact m

theorem inherit_depth (a : Charted n η χ y)
    (t : Pieces.Band n κ η Xᶜ)
    (r : ∀ k < η.1, ∀ i ∈ Old.area n η k, i ∈ X → ¬Weave.marked N H b χ η k)
    (u : Slice.Depth n κ (Weave.marked N H b χ κ) t₀) :
    Slice.Depth n η (Weave.marked N H b χ η) t₀ := by
  intro i
  have q (k : ℕ) (h : k ∈ (range η.1).filter fun k =>
      Weave.marked N H b χ η k ∧ i ∈ Old.area n η k) : ∃ l, Mount n κ η l k := by
    obtain ⟨g,v,j⟩ := mem_filter.mp h
    exact t.source _ (mem_range.mp g) _ j (fun x => r _ (mem_range.mp g) _ j x v)
  choose! g v using q
  refine le_trans (card_le_card_of_injOn g ?_ ?_) (u i)
  · intro k h
    have m := v k h
    refine mem_filter.mpr ⟨mem_range.mpr m.old,?_⟩
    rw [Weave.marked,m.zone,m.tip]
    exact (mem_filter.mp h).2
  intro k h l e y
  exact (v k h).unique a (y.symm ▸ v l e)

end Pinnacle
end NR53.Repair.Actual.Middle.Veil
