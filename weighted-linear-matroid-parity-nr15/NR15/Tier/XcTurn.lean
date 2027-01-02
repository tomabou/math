import NR15.Tier.XbMount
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


def previous (w : Review.Data F) := Splice.publish (w.file.tape,w.runs)

def recorded (n : ℕ) (w : Review.Data F) := future n (previous w)

namespace JoinedAt
variable (s₁ : JoinedAt n d b W solver w c τ φ z μ X C M G D a₀ α β P A₀ E B p q O M')
include s₁

theorem sound (t : w.file.tape.2.1.1 = n) : Splice.Sound n (previous w) := by
  have v := s₁.intro.supply.ready.directory.indexed
  refine ⟨t,v.partition,?_⟩
  intro k b o l h i e q z
  change Flat.image 0 w.runs.1.1 w.file.tape.2.1.1 w.runs.2.2 (k*w.file.tape.2.1.1+i) = o
  change k < w.runs.1.1 at b
  change i < w.file.tape.2.1.1 at e
  rw [Nat.mul_comm k,Flat.read _ _ b e]
  refine v.hit k b o l h i (e.trans_eq (t.trans s₁.intro.supply.ready.width.symm)) ?_
  change w.file.tape.2.2 o i - (if decide (i = (w.file.tape.2.1.2 o).1) then 1 else 0) ≠ 0
  change i ≠ (w.file.tape.2.1.2 o).1 at q
  simp only [decide_eq_true_eq,ite_eq_right q,sub_zero]
  exact z

set_option maxHeartbeats 1300000 in
theorem probe (t : w.file.tape.2.1.1 = n)
    (iss : Uncut.Issuer F) (h : HotSolves solver) :
    Shoal.Probe (Review.hot_output solver w).2.2
      (Review.woven (recorded n w) solver w) b G D := by
  have a := s₁.intro.supply
  obtain ⟨Y₀,f⟩ := a.kept
  have s := Transit.sane f.taped a.ready.size
  have v : Reel.Bundle n w.file.tape w.runs.1 (recorded n w) :=
    ⟨s,_,_,grouped (s₁.sound t),rfl⟩
  have l := orderly f.taped a.ready.size
  have k := s₁.service
  obtain ⟨_,u⟩ := k.joined.kept
  have l' := orderly u.taped k.joined.count
  have s' := Transit.sane u.taped k.joined.count
  have al : Alike w.file.tape w.file.tape (revised w n) :=
    ⟨rfl,fun _ _ _ => rfl,fun _ _ _ => rfl⟩
  have j := a.ready.buffered iss h al v l l' s' s₁.gauge k.joined.rows
  have g := a.ready.sized iss h al v l l' s'
  rw [s₁.cap,a.ready.width] at g
  exact ⟨j.old,j.new,j.units,k.joined.rows,j.finish (pulls_full k.pulls),g⟩

end JoinedAt
end Pinnacle
end NR53.Repair.Actual.Middle.Veil
