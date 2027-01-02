import NR15.Shore.Packet
import NR15.Tier.NdClean
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High.Logbook

open NR53 NR15 Finset
open scoped Classical
open NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar
variable {F : Type} [Field F] [DecidableEq F] {n k l a b t s : ℕ}
  {i j : Fin n} {f g : Replace.Packet F}
  {p q : Pile F} {x y : Cabinet F}
local notation "P" => Old.area n f

open NR53.Phys.Bands
local notation "U" => Prod.fst f

local notation "Q" => Old.area n g
local notation "V" => Prod.fst g
open NR53.Repair.Actual.Middle NR53.Branched.Rescan.Renew NR53.Wedge
variable {d r m : ℕ} {out : Raise.Done F} {labels : Mem ℕ} {v₀ : Grid F}
  {α : Spin.Structure (Fin n)} {π σ χ : Fin n → ℤ} {B : FamilyOut F (Fin n)}
  {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {θ : Bool}

open NR53.Wedge.Spin NR53.Wedge.Spin.Fold
variable {cap : Fin n → ℕ} {f' : Replace.Packet F} {μ : Fin n → Prop} {X Y : Refill.File F}

open NR53.Phys.Reader NR53.Repair.Actual.Forest
variable [NeZero n] {z : Cabinet F} {D : Tableau F} {r₀ p₀ h₀ : ℕ}
  {J : Selection p₀} {S : Selection r₀} {T : Mat F r₀ p₀}
  {τ : Reprice.Task (Ordinary.Name p₀ S) n} {c : Fin p₀ → ℤ}
  {L : Prices r₀ h₀} {l₀ : Ordinary.Answer} {v : Addr}


open NR53.Wedge.Spin.Fold NR53.Branched.Reduce.Peel NR53.Repair
variable {mp : Mem (ℕ × F × F)} {μ₀ : Fin n → Fin n} {xs : List (Slip F (Fin n))}
  {Z : Matrix (Fin n) (Fin n) F}


def dial (mp : Mem (ℕ × F × F)) : Sparse.Diagonal F :=
  fun i => if (mp i).2.2 = 0 then (i,(mp i).2) else mp i

theorem lines {w : Fin n → F × F} (h : Good μ₀ w mp) (i : Fin n) :
    Line (dial mp) (Gauge.byPair μ₀ (fun j => (mp j.val).2)) i := by
  by_cases a : (mp i.val).2.2 = 0
  · exact ⟨i,by simp [dial,a],fun k => by
      simp [dial,Gauge.byPair,a]⟩
  exact ⟨μ₀ i,by simpa only [dial,ite_eq_right a] using (h i).2.resolve_left a,
    fun k => by simp [dial,Gauge.byPair,a]⟩

theorem turn_pair (b : Branched.Twin (Branched.layout τ) (Branched.signs (rowBits n d)))
    (u : Good (Gauge.peer τ) (totalMix (Gauge.peer τ) xs) mp)
    (v : Good (Branched.layout τ).peer (totalMix (Branched.layout τ).peer xs) mp) :
    Transmit.Block d (Gauge.axesMap τ mp) := by
  apply Transmit.separated
  intro i j h
  by_cases s : i = j
  · rw [s]
  have y : (mp i.val).2.2 ≠ 0 := by
    intro z
    simp [Gauge.axesMap,Gauge.byPair,Skew.axis,Pi.single_apply,s,Ne.symm s,z] at h
  have p : Gauge.peer τ i = j := by
    by_contra p
    simp [Gauge.axesMap,Gauge.byPair,Skew.axis,Pi.single_apply,s,Ne.symm s,p,Ne.symm p] at h
  have r : (Branched.layout τ).peer i = j :=
    (Fin.ext (((v i).2.resolve_left y).symm.trans ((u i).2.resolve_left y))).trans p
  have a := Layout.same_side b i
  rw [r] at a
  simpa [rowBits] using Bool.eq_iff_iff.mp a.symm


end NR15.Root.High.Logbook
