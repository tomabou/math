import NR53.FrostRoot
import NR53.Cabinet

/-! The total number of light-axis visits telescopes along the non-full portions of the hierarchy. -/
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

section

def receding (_w : Look R x P) := univ.filter fun i : Fin n => flagsAt x n i.val = true
def depthSum (w : Look R x P) := ∑ i, w.depthAt i
def splitting (w : Look R x P) :=
  univ.filter fun i => w.guide.stage.pin i ≠ w.childHub i

theorem depthSum_le (w : Look R x P) : depthSum w ≤ n*Nat.log 2 n := by
  have q (i : Fin n) (_ : i ∈ univ) : w.depthAt i ≤ Nat.log 2 n := by
    unfold depthAt
    split
    · exact Nat.zero_le _
    apply Nat.log_mono_right
    simpa only [widthAt,Fintype.card_fin] using (card_le_univ (univ.filter fun j => w.guide.stage.pin j = w.guide.stage.pin i))
  simpa only [depthSum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using sum_le_sum q

include y in
theorem depthSum_step : (receding w).card + depthSum y ≤ depthSum w := by
  rw [receding,card_filter,depthSum,depthSum,← sum_add_distrib]
  exact sum_le_sum fun i _ => w.light_one y w.flags_halved i

end

/-! At an opening, the required new child label is already on the old stack. -/
theorem opening_child (a : w.opening (w.parts.ofAxis i)) :
    (Pile.top (x.2 i.val)).2.1 = (w.childHub i).val := by
  have g : (Pile.top (w.stored i)).2.1 = (w.peel.pin i).val :=
    ((w.peel.valid _).popped a).points.head i rfl
  have t : w.guide.stage.level i = 1 := w.shortening i a
  change (Pile.top (Save.record w.guide x.1.1.1.1 (piles n x) (elapsed x) i)).2.1 = _ at g
  rw [Save.record] at g
  split at g
  · exact g
  · simp only [Save.update,t,show (1:ℕ) ≠ 2 by decide,↓reduceIte] at g
    exact g

theorem root_of_change (b : i ∈ splitting w) : w.guide.stage.pin i ∈ w.openingRoots :=
  w.root_changed i (Ne.symm (mem_filter.mp b).2)

theorem opening_self (w : Look R x P) (i : Fin n) :
    w.guide.stage.pin i ∈ w.openingRoots ↔ w.opening (w.parts.ofAxis i) := by
  have e : w.parts.ofAxis (w.guide.stage.pin i) = w.parts.ofAxis i :=
    Subtype.ext (w.guide.stage.fixed i)
  simp only [openingRoots,mem_filter,mem_univ,true_and,w.guide.stage.fixed,and_true,e]

end NR53.Front.Look.ScanEnv
