import NR53.ResumeAdvance
import NR53.RollWidth

/-! Run a complete sparse scan and construct the next permanent order from the same execution. -/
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

theorem sparse_order (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (Packet F) (Pause F × Log.Book × Reserve.Strand.Payload F)) (C : ℕ), 0 < C ∧
    ∀ {n : ℕ} {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
      {x : Cabinet F} {P : H → FamilyOut F (Fin n)} {w : Look R x P}
      {c : w.ScanEnv} {tips : Mem ℕ} {roots : Ids}
      (h : Opening c tips roots), roots.1 ≤ w.openingRoots.card →
      c.chart.2.1 = (litData (hopBack x).1.1).2.1 → logFactor n ≤ c.β →
      n ≤ 2^c.height → c.tree.1.2+4*n ≤ OrderTree.limit c.height →
      let z := p.run (c.pack tips roots)
      ∃ v T t e j m l, Scanned h.beginAt z.1.1 v T t e j m l ∧
        ∀ y : Look w.peel.hubs (hopBack x) w.peel.parts,
          z.1.2.2 = Reserve.Strand.payload (c.source z.1.1) ∧
          Advances c y v C z.1.2.1 z.1.1 z.2 := by
  obtain ⟨p,C,pos,t⟩ := sparse_scan F
  obtain ⟨b⟩ := restorer F
  refine ⟨tandem p b,C+b.rate,by omega,?_⟩
  intro n U H _ D R x P w c tips roots h k a o z g
  obtain ⟨v,T,d,e,j,m,l,f,r⟩ := t h k
  rw [tandem_run p b a]
  exact ⟨v,T,d,e,j,m,l,f,fun y => f.advance y pos (r y) b o z g⟩

end NR53.Front.Look.ScanEnv
