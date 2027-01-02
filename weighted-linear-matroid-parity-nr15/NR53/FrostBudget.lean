import NR53.FrostBound
import NR53.ChangeLookFuel

/-! The physical opening potential covers all changed members, even for groups that are not light. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}
variable {α κ α' : ℕ} {g : OrderTree.Log.Book}
open Reserve.Panel
variable {s : Pause F} {d₀ : Delayed.Desk F w.peel.Tops (Fin n)} {T : Finset ℕ}
  {q : Reserve.Index} {a : c.Place} {t₄ e₄ j₄ m₄ : ℕ}
variable {a₀ b₀ v₀ v₁ : Delayed.Desk F w.peel.Tops (Fin n)}
  {axis root d h₀ : Fin n} {names : Mem ℕ} {r₀ : Fin n → F} {N : ℕ}
variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
variable {extras : Mem Recall.Label} {order : RankMap} {old : Mem ℕ}
open OrderTree.Log.Renew
variable {b₁ b₂ : ℕ} {g₁ : Mem ℕ} {i' : Fin n}
variable {src : Ids} {i₀ i₁ : Fin n}
open Skew.Hubs.Strand
variable {B₀ : ℕ} {b₂' : Fin n → Fin n}

variable {tips : Mem ℕ} {roots : Ids} {stops : ℕ}

open Reserve.Strand

variable {D₀ D₁ : Reserve.Index} {d : Reserve.Shelf} {A : Finset (Fin n)}
  {f : Fin n → Fin n} {b₃ : Mem ℕ} {tables : Reserve.Strand.Routes}
variable {index : Reserve.Strand.Register} {A₁ : Finset (Fin n)} {f₁ : Fin n → Fin n}
variable {a₃ : Filing} {f₂ : Mem ℕ}
variable {top baseKey : Mem ℕ} {lit : Reserve.Index} {raw : Mem (Pile F)}
  {a₄ : Filing} {k₄ : ℕ} {j₀ : Fin n}

open Phys.Uncut Phys.Reader.Collect
open Held.Online.Flex.Mass Held.Online.Flex

theorem splits_le {θ : Mem ℕ} (z : Phys.Uncut.Labels w.guide.stage.pin θ) :
    (splitting w).card ≤ (alteredAt (n+1) (owners (hopBack x)) θ).card := by
  have b := owner_labels w.next.root.data
  refine card_le_card_of_injOn (fun i : Fin n => i.val+1) ?_ ?_
  · intro i h
    apply mem_altered.mpr
    refine ⟨Nat.succ_lt_succ i.isLt,fun e => ?_⟩
    exact (mem_filter.mp h).2 (Fin.ext (Nat.succ.inj
      ((z.axis i).symm.trans (e.symm.trans (b.axis i)))))
  exact fun _ _ _ _ e => Fin.ext (Nat.succ.inj e)

def splitReserve (w : Look R x P) := w.openFuel + depthSum w + 3*w.dueSum

include y in
theorem split_reserve {ζ : Pocket F} (p : Denotes x n ζ) (o : Ordered n x)
    (g : Held.Frame F) :
    (splitting w).card + (receding w).card + 3*w.openingRoots.card + splitReserve y ≤
      splitReserve w := by
  have k := w.pay_openFuel y p o g
  have e := splits_le (marks_stage w p g)
  have z := depthSum_step y
  have l := w.pay_roots y
  unfold splitReserve
  omega

end NR53.Front.Look.ScanEnv
