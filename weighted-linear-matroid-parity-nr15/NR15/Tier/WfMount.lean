import NR15.Tier.WeMount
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


structure Image (m : Menu n) (root : Fin n → Fin n) (X : Set (Fin n)) (d : ℕ)
    (z : Cabinet F) (J K : Matrix (Fin n) (Fin n) F) (γ : Upper (Fin n))
    (P : FamilyOut F (Fin n)) (A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)) : Prop where
  detail : Printed m root X z J (mat A₀) γ P A₀
  taped : Charted n (logbook z) (rowBits n d) z
  sorted : Canopy.Sorted n (logbook z)
  legal : Cedar.Legal n (logbook z)
  width : (Repair.printed z).1 = (n,d)
  gate : Permit m root X z
  roots : Roots root (currentPin n z) (shade n z) (evalAt n z.1.1.1.2) (piles n z) K (mat A₀)
  restore : Uncut.change K (mat A₀) = J
  line : Slice.fullTable (logbook z) J = K

theorem capture (p₀ : Permit m τ.root X z)
    (w : StageAt τ f z V K M) (a : Uncut.change K M = J)
    (l : (Repair.printed z).1 = (n,d)) (u : State n k z) :
    ∃ γ P A₀, Image m τ.root X d z J K γ P A₀ := by
  obtain ⟨γ,P,A₀,v,x,s,b⟩ := plate p₀ w l u.sums
  subst M J
  have g := v.kept
  rw [color_of l] at g
  refine ⟨γ,P,A₀,v,x,s,legal_kept g (ripened v.leaves) v.count,l,p₀,roots_for w,rfl,?_⟩
  have h : IsUnit (chain (Reel.step n (logbook z)) (fun _ => True) (logbook z).1) :=
    Filtered.unit (fun _ b _ => change_unit (x.tape.diag _ b))
  rw [Glass.basis_eq g.taped v.count,transport_change,Slice.fullTable,Slice.through,
    transport_comp,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h),transport_one]

theorem photograph
    (a : Under m τ φ X H₀ (rowBits n d))
    (l : Restored (invoice y τ L J) (currentPin n y)
      (evalAt n y.1.1.1.2) (piles n y) K D (z,V))
    (t : (Repair.printed y).1 = (n,d)) (u : State n 2 z)
    (flat : ∀ i ∉ X, (piles n y i).2.1 = 0)
    (valid : ∀ i, TrueDepth (piles n y i)) :
    ∃ γ P A₀, Image m τ.root X d z J (transport D K) γ P A₀ := by
  obtain ⟨N,v,e⟩ := l.table
  have m₀ : (Repair.printed z).1 = (n,d) :=
    l.width.trans (congrArg (fun j => (n,j)) (congrArg Prod.snd t))
  apply capture (n:=n) _ v e m₀ u
  apply gate v (congrArg Prod.fst m₀) a.serves a.closed
  intro i b
  have s := l.time i
  have f := flat i b
  have x : Repair.length (piles n y i) = 0 := by
    simp [Repair.length,f,(valid i).head.mpr f]
  have r : (piles n z i).1 ≤ Repair.length (piles n z i) := Nat.le_add_right _ _
  apply ((roots_for v).valid i).head.mp
  change |leafPrice n z i - (invoice y τ L J).init i| + (Repair.length (piles n z i) : ℤ) ≤ _ at s
  have := abs_nonneg (leafPrice n z i - (invoice y τ L J).init i)
  exact Nat.eq_zero_of_le_zero (r.trans (by omega))

end Pinnacle
end NR53.Repair.Actual.Middle.Veil
