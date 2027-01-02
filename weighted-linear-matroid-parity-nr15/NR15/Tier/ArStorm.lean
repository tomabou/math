import NR15.Tier.AqStorm
import NR15.Flag.MatchingRetie
import NR15.Flag.RTEcho
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Spin.Deferred Branched Branched.Rescan.Period
open NR15 NR15.Root NR15.Watch NR15.Flag
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {κ κ' : Replace.Packet F} {i j t : Fin n} {b k o l d : ℕ}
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


open NR15.Root.Mid Branched.Restart Period.Bound
variable {x₁ : Pencil F} {y₁ : Atlas F} {S₀ S : Selection r₁} {s : S ⊆ S₀}
    {task : Reprice.Task (Ordinary.Name p₁ S₀) n} {c ξ ζ : Upper (Fin n)}
    {Q P₁ P₂ : FamilyOut F (Fin n)}
    {E E₁ E₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {A O₁ : Wedge.Form F (Fin n → F)} {σ : Fin n → ℤ}
    {z₀ : Shelf F} {U V₀ W₀ : Grid F} {D' : Postorder.Split.Table} {p₀ : Mem ℕ}
    {a : Mem ℕ} {h₁ : Mem F} {u₁ : Addr} {symbols : Mem Bool}

open Lobby Glass
variable {j₁ : Fin n → Fin n}

open Intake
variable {buf : Buffer F} {M' : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {p₂ : ℕ} {a₁ : Layout p₂ (∅ : Selection 0) n} {U₂ : Grid F}
    {q₁ : Fin n → ℤ}


namespace Express
universe ug
variable {ex : NR15.Exception.Solver.{ug} F} {Q₁ Q₂ : ℕ}

open NR15.Height NR15.Tier.Track NR15.Root.Tidy
variable {ι₀ : ℕ → ℕ}

open NR15.Laurel
variable {χ₁ : Fin n → Bool}

open NR15.Flag.RT
variable {r : Bool} {chk chk₁ : Check F (Fin n)}
  {rel : Fin n → Fin n → Prop} {Δ : Set (Fin n)}


structure Staged (κ : Replace.Packet F) (π : Fin n → ℤ) (J : Matrix (Fin n) (Fin n) F)
    (k : ℕ) (L : Set (Fin n)) (π' p' : Fin n → ℤ)
    (A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)) : Prop where
  set : L = Old.area n κ k
  base : ∀ i ∈ L, π' i = π i
  tips : ∀ i ∈ L, p' i = (replica n π κ).price n (k+1) i
  cols : ∀ i ∈ L, mat A (axis F i) = Old.basis n κ (k+1) (axis F i)
  form : ∀ i ∈ L, ∀ j ∈ L, physical (Spin.form A) i j = J i j
  spin : Wedge.Spin A
  confined : Confined A L

theorem virgin (h : (orderTag n κ).Fresh o L) (r : o ≤ κ.1) (st : Match.Straight n χ κ)
    (m : i ∈ L) : Old.basis n κ o (axis F i) = axis F i := by
  induction o with
  | zero => rfl
  | succ o ih =>
    have a : i ∉ Old.area n κ o := h _ (Nat.lt_succ_self _) i m
    have b := ih (fun l e => h _ (Nat.lt_succ_of_lt e)) (Nat.le_of_succ_le r)
    have c : Old.delta n κ o i = 0 := by
      by_contra e
      exact a (st.inside _ r i e)
    ext j
    have f : Old.basis n κ (o+1) (axis F i) j =
        Old.basis n κ o (axis F i) j + gain κ (axis F i) j o :=
      Vote.file_next _ _ (replica n (fun _ => 0) κ) o
    rw [f,gain,b,dot_axis,c,ite_self,add_zero]

theorem staged (st : Match.Straight n χ κ)
    (q : Upper.Kept (orderTag n κ).Known r o γ root π' p σ P A₀)
    (f : (orderTag n κ).Fresh o γ.zone) (base : ∀ i ∈ γ.zone, π' i = π i)
    (fit : FitsInside γ.full A₀ J) (one : ∀ i ∈ γ.zone, ∀ j ∈ γ.zone, γ.full.together i j)
    (z : γ.zone = Old.area n κ k) (t : o + γ.nodes = k+1) (b : k < κ.1) :
    Staged κ π J k γ.zone π' p A₀ := by
  refine ⟨z,base,?_,?_,fun i x j y => fit i j (one i x j y),
    q.clean.build.operator,q.clean.build.confined⟩
  · intro i x
    rw [← t]
    exact (NR15.Root.Labels.line (y:=replica n π κ) q.taped f
      (fun i u => (base i u).trans (by symm; exact dite_eq_left i.isLt)) i x).symm
  intro i x
  rw [← t,NR15.Flag.Glass.under q.taped,LinearMap.comp_apply,virgin f (by omega) st x]


end Express
end Pinnacle
end NR53.Repair.Actual.Middle.Veil
