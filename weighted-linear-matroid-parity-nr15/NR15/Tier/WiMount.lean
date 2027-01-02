import NR15.Tier.WhMount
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


theorem duplicate {t₀ : Postorder.Split.Table} {p₀ : Mem ℕ}
    (j : κ.2.1.1 = n) (e : Splice.Sound n (Retie.next n κ x.2,t₀,p₀))
    (u : Laurel.Preserved n (proxy x κ) (proxy x (Retie.next n κ x.2))
      (Pine.plain n κ (fun _ => False))) :
    Splice.Sound n (κ,t₀,p₀) := by
  have a (k : ℕ) (d : k < κ.1) := u.same k ⟨d,fun ⟨_,_,w⟩ => w⟩
  refine ⟨j,e.blocks.rename id (fun k d => (a k d).pin),?_⟩
  intro k h o l r i v w y
  have t : o < κ.1 := r.trans_le (e.blocks.upper h)
  have r' : i < n := (show i < κ.2.1.1 from v).trans_eq j
  have b : (κ.2.1.2 o).1 = ((Retie.next n κ x.2).2.1.2 o).1 := (a o t).pin
  have c : κ.2.2 o i = (Retie.next n κ x.2).2.2 o i := (a o t).col ⟨i,r'⟩
  change p₀ (k*κ.2.1.1+i) = o
  rw [j]
  exact e.tracks k h o l r i r' (b ▸ (show i ≠ (κ.2.1.2 o).1 from w))
    (c ▸ (show κ.2.2 o i ≠ 0 from y))

structure Directory (n d : ℕ) [NeZero n] (z : Cabinet F) : Prop where
  source : Observed.Source n d z
  license : Release.Verified n d (logbook z) (rawFees n z) (Uncut.thin z).2
    (Roll.depth (Roll.layer z))
  traces : Reduce.Peel.Trace n (logbook z) (logbook z)
  raw : Slice.Raw n (Branched.rowBits n d) (logbook z)
    (storedGuide n d z).2.1 (storedGuide n d z).2.2

theorem Directory.rows (v : Directory n d z) :
    (logbook z).1 ≤ 10*n := short_enough v.source v.traces

theorem Directory.bound (v : Directory n d z) (r : d ≤ n) :
    (storedGuide n d z).2.1.1 ≤ 4*d+2 := by
  have w : (storedGuide n d z).2.1.1 ≤ 4*#(Bands.rowSet n (Retie.lit n d))+2+0 :=
    v.license.valid.result.2
  rw [Observed.row_count r] at w
  exact w

set_option maxHeartbeats 1000000 in
theorem Image.directory (u : Image m τ.root X d z J K γ P A₀)
    (a : Under m τ φ X H₀ (Branched.rowBits n d)) (p₀ : Payments τ.root (leafPrice n z) τ.base)
    (s : Observed.Source n d z) (b : Wide n (logbook z)) (c : Cedar.Distinct n (logbook z))
    (g : Graded J (Branched.rowBits n d) Bool.not)
    (h : Pine.Condition n (replica n (leafPrice n z) (logbook z)) (fun _ => False)) :
    Directory n d z := by
  obtain ⟨v,q,Q,A₁,K₁,e⟩ := u.prep a p₀ s b c g
  refine ⟨s,v,u.silent s b c,u.taped.tape,?_⟩
  have t := u.detail.kept
  rw [color_of u.width] at t
  let x : Tableau F := ((n,fun _ => false,fun _ _ => 0),rawFees n z)
  have h₀ : Pine.Proper n x (logbook z) (fun _ => False) := Pine.proper h
  have l := preserved_upper (x:=x) t u.detail.count e.tape e.played (fun i _ => pad_axis _ _ i) h₀
  apply duplicate (x:=x) _ v.sound l
  exact (intact_extract s.rapid).1

end Pinnacle
end NR53.Repair.Actual.Middle.Veil
