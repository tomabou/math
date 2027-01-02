import NR53.DawnLive
import NR53.DawnSide

/-! Reading the first two names in a group and their activity bits determines every member's passive predicate. -/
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
variable {a₅ : Filing} {ζ : Pocket F} {M' D' E' : ℕ} {h : Opening c tips roots}
variable {side₀ : Bool} {g₂ : ℕ} {W : Mem ℕ} {i₂ : Fin n} {l₀ : ℕ}

def ActiveRead (w : Look R x P) (g : Log.Book) :=
  ∀ i : Fin n, Log.member g i.val = true ↔ w.guide.active i

theorem access_log {T : Finset ℕ} {ρ : Fin n → ℕ}
    (r : Log.Shows k T g w.dye w.ranksIn ρ) : ActiveRead w g := by
  intro i
  rw [r.member_iff i,ranksIn,mem_filter]
  exact and_iff_right (mem_univ _)

def Finer (w : Look R x P) (f : Fin n → Fin n) :=
  ∀ i j, f i = f j → w.guide.stage.pin i = w.guide.stage.pin j

theorem child_finer (w : Look R x P) : Finer w w.childHub := by
  intro i j q
  have e : w.afterHubs.ofAxis i = w.afterHubs.ofAxis j :=
    (w.afterHubs.own _).symm.trans ((congrArg w.afterHubs.ofAxis q).trans (w.afterHubs.own _))
  exact congrArg Subtype.val (w.parent_of_child e)

theorem passive_bit (a : Filed w.guide.stage.pin a₃) (u : ActiveRead w g) (i : Fin n) :
    let p := (w.guide.stage.pin i).val
    (if Log.member g p then i.val ≠ p
      else Log.member g (alternative a₃ p) = true ∧ i.val = p) ↔ w.guide.velocity i = 1 := by
  dsimp only
  obtain ⟨j,l,b,d⟩ := a.alternate i
  rw [l,same_passive w i i rfl]
  simp only [u _,leader_status,other_status w i j b d,ne_eq,Fin.val_inj]

end NR53.Front.Look.ScanEnv
