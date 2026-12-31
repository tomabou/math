import NR53.PeakJoin
import NR53.PeakProof

/-! The indexed scan implements both required parent interfaces, preserving the coefficient of its stored potential. -/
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

theorem sparse_peaks (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (Packet F) (Summary F))
      (read : Code F ((Drawer F × Mem ℕ) × ℕ) (ℕ × ℕ)) (C K L : ℕ), 0 < C ∧
    ∀ {n : ℕ} {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
      {x : Cabinet F} {P : H → FamilyOut F (Fin n)} {w : Look R x P}
      {c : w.ScanEnv} {tips : Mem ℕ} {roots : Ids}
      (h : Opening c tips roots), roots.1 ≤ w.openingRoots.card →
      c.chart = litData (hopBack x).1.1 → logFactor n ≤ c.β →
      n ≤ 2^c.height → c.tree.1.2+4*n ≤ OrderTree.limit c.height →
      ∀ y : Look w.peel.hubs (hopBack x) w.peel.parts,
      let z := p.run (c.pack tips roots)
      let s := z.1.1.1
      ∃ v T t e j m l, Scanned h.beginAt s v T t e j m l ∧
        z.1.2 = (c.drawer s,c.bestList s) ∧ Financed c y v C K z.1.1.2.1 s z.2 ∧
        y.Memorized (w.nextOrder y v) c.award (c.slim s) ∧
        y.PeakPins c.award (c.slim s) (c.selectedPins s) ∧
        ∀ i : Fin n, let a := read.run (z.1.2,i.val)
          a.1 = (c.slim s i.val,c.selectedPins s i.val) ∧ a.2 ≤ L*c.speed := by
  obtain ⟨p,_,C,K,_,pos,t⟩ := sparse_parents F
  obtain ⟨b,U₀,v⟩ := leaders_program F
  obtain ⟨r,L,g⟩ := pair_program F
  refine ⟨addPeaks p b,r,C,K+U₀,L,pos,?_⟩
  intro n U H _ D R x P w c tips roots h l a o z k y
  obtain ⟨d,T,t₁,t₂,j,m,f,q,e,A,_⟩ := t h l a o z k y
  rw [addPeaks_run p b (fun z => (v z).1) e]
  let s := (p.run (c.pack tips roots)).1.1.1
  obtain ⟨p₀,p₁⟩ := q.slim_spec y a o rfl
  refine ⟨d,T,t₁,t₂,j,m,f,q,rfl,A.more y ?_,p₀,p₁,fun i => ?_⟩
  · exact (v (c.drawer s)).2.trans (Nat.mul_le_mul_left U₀ (q.tab_cost y a o))
  obtain ⟨e₀,t₀⟩ := g (c.drawer s) (c.bestList s) i.val
  exact ⟨e₀,t₀.trans (Nat.mul_le_mul_left L q.query_limit)⟩

end NR53.Front.Look.ScanEnv
