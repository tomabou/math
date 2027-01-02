import NR15.Tier.XxPaired
import NR15.Root.MdGuided
import NR15.Flag.GlassBasis
import NR15.Flag.RailGrant
import NR15.Flag.RailRestore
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

open NR15.Reel NR15.Shoal NR15.Log Transit
open Postorder Postorder.Split

variable {m₁ : Mem Bool} {Q₁ Q₂ : ℕ} {strip : Splice.Strip F} {V₁ V₂ : Matrix (Fin n) (Fin n) F}


def EmptyBorder (n : ℕ) (κ : Replace.Packet F) :=
  ∀ k i : ℕ, κ.1 ≤ k ∨ n ≤ i → κ.2.2 k i = 0

theorem clean_push {z : Roll.Layer F} (u : EmptyBorder z.1.1.1 κ) :
    EmptyBorder z.1.1.1 (Collect.push z κ) := by
  intro k i h
  change store κ.2.2 κ.1 (Collect.column z (Roll.pivot z)
    (Collect.area z (Roll.pivot z))) k i = 0
  change κ.1+1 ≤ k ∨ z.1.1.1 ≤ i at h
  by_cases a : k = κ.1
  · subst k
    rw [store_same,Collect.column,tab_out _ _ (by omega)]
  rw [store_other _ _ a]
  exact u k i (by omega)

theorem clean_walk {z : Roll.Layer F} (t : ℕ) (u : EmptyBorder z.1.1.1 κ) :
    EmptyBorder z.1.1.1 (Collect.walk t z κ).1 := by
  induction t generalizing z κ with
  | zero => exact u
  | succ t ih =>
    cases h : Roll.pending z with
    | false => rw [Collect.done h];exact u
    | true =>
      rw [Collect.step h]
      have v := ih (z:=Collect.kids z) u
      exact ih (z:=Collect.tail z) (clean_push (z:=z) v)

def PrintedBook (n d : ℕ) (z : Cabinet F) :=
  (logbook z).2.2 = (Release.report n d z).1.2.2

theorem printed_of (w : (Roll.layer z).1.1.1 = n)
    (b : Wide n (logbook z)) (r : Directory n d z)
    (e : ∀ k < (logbook z).1, ∀ i : Fin n,
      (logbook z).2.2 k i.val = (Retie.next n (logbook z) (rawFees n z)).2.2 k i.val) :
    PrintedBook n d z := by
  unfold PrintedBook
  rw [r.actual b]
  have u : EmptyBorder n (logbook z) := by
    rw [← w]
    exact clean_walk (z:=Roll.layer z) _ (κ:=Collect.start _) (fun _ _ _ => rfl)
  funext k i
  change _ = (Retie.next n (logbook z) (rawFees n z)).2.2 k i
  by_cases g : k < (logbook z).1 ∧ i < n
  · exact e k g.1 ⟨i,g.2⟩
  rw [u k i (by omega)]
  simp only [Retie.next,Postorder.Job.refreshed,Postorder.Job.newCols,Postorder.Job.width,Postorder.Job.count,Retie.job,boundPacket]
  rw [rectangle]
  by_cases l : k < (logbook z).1
  · rw [tab_in _ _ l,tab_out _ _ (show n ≤ i by omega)]
  rw [tab_out _ _ (le_of_not_gt l)]

set_option maxHeartbeats 1600000 in
theorem Founded.printed
    (a : Founded n d N H R b₁ t₀ T z')
    (q₀ : Beginning m τ φ X₀ H₀ L d T z K)
    (v : Fallen n z T y δ) (width : (Repair.printed y).1 = (n,d))
    (t : Restored (invoice y τ L J) (currentPin n y) (evalAt n y.1.1.1.2)
      (piles n y) C D (z',V))
    (g : Graded J (rowBits n d) Bool.not) :
    PrintedBook n d z' := by
  have f : ∀ i ∉ X₀, (piles n y i).2.1 = 0 := by
    intro i x
    change depthOf y i = 0
    rw [v.height,show depthOf z i = 0 from q₀.flat i x,Nat.zero_sub]
  obtain ⟨γ,P,A₀,u⟩ := photograph q₀.task t width a.state f (intact v)
  obtain ⟨M,a₁,_⟩ := t.table
  obtain ⟨_,q,Q,A₁,K₁,e⟩ := u.prep q₀.task a₁.tolls.2 a.seen.source a.wide a.distinct g
  have t := u.detail.kept
  rw [color_of u.width] at t
  let x : Tableau F := ((n,fun _ => false,fun _ _ => 0),rawFees n z')
  have h₀ : Pine.Proper n x (logbook z') (fun _ => False) := Pine.proper a.rated
  have l := preserved_upper (x:=x) t u.detail.count e.tape e.played (fun i _ => pad_axis _ _ i) h₀
  apply printed_of a.seen.source.rapid.size a.wide a.seen
  intro k h i
  exact (l.same k ⟨h,fun ⟨_,_,w⟩ => w⟩).col i

end Pinnacle
end NR53.Repair.Actual.Middle.Veil
