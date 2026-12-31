import NR53.ReedAttach
import NR53.ReedExact

/-! One total piece of code computes both change lists with their physical counts. -/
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

theorem changes_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (Packet F × Summary F) (Reserve.Shelf × ChangeSet)) (C K : ℕ),
    ∀ {n : ℕ} {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
      {x : Cabinet F} {P : H → FamilyOut F (Fin n)} {w : Look R x P}
      {c : w.ScanEnv} {tips : Mem ℕ} {roots : Ids} {z : Summary F},
      c.chart = litData (hopBack x).1.1 → z.2 = (c.drawer z.1.1,c.bestList z.1.1) →
      let a := p.run (c.pack tips roots,z)
      let l := c.changesAt z.1.1 roots
      a.1 = (l,flipLists c.tree z.1.2.1 l.1) ∧
      ∃ t k, a.2 = t+k ∧ t ≤ C*frontCost (c.source z.1.1) (c.poolAt z.1.1) roots ∧
        k ≤ K*(l.1.1+1) := by
  obtain ⟨p,C,t⟩ := list_program F
  obtain ⟨v,K,r⟩ := flip_program F
  refine ⟨recordKeys p v,C,K,?_⟩
  intro n U H _ D R x P w c tips roots z h g
  obtain ⟨a,b⟩ := t (tips:=tips) (roots:=roots) h g
  dsimp only
  rw [recordKeys_run,a]
  obtain ⟨m,k⟩ := r c.tree z.1.2.1 (c.changesAt z.1.1 roots).1
  exact ⟨congrArg (Prod.mk _) m,_,_,rfl,b,k⟩

end NR53.Front.Look.ScanEnv
