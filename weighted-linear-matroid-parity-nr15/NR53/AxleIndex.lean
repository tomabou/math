import NR53.AxleWire
import NR53.AxleSample
import NR53.ResumeTheorem

/-! The sole input is the scan packet. One actual execution produces the next order and a reusable physical index for every coordinate. -/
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

theorem sparse_index (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (Packet F) (Print F × Reserve.Strand.Surface F))
      (read : Code F (Reserve.Strand.Surface F × ℕ) (Reserve.Strand.Sample F))
      (C K : ℕ), 0 < C ∧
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
        z.1.1.2.2 = Reserve.Strand.payload (c.source s) ∧ z.1.2 = c.surface s ∧
        Advances c y v C z.1.1.2.1 s z.2 ∧
        ∀ i : Fin n, let a := read.run (z.1.2,i.val)
          a.1 = Reserve.Strand.pointAt (contact (hopBack x)) i.val ∧
          Reserve.Strand.scalar i.val a.1 = factorAt (contact (hopBack x)) i.val ∧
          a.2 ≤ K*c.speed := by
  obtain ⟨p,C,pos,t⟩ := sparse_order F
  obtain ⟨read,K,r⟩ := Reserve.Strand.inspect_program F
  refine ⟨recordScan p,read,C,K,pos,?_⟩
  intro n U H _ D R x P w c tips roots h l a o z g y
  have w₁ : c.chart.2.1 = (litData (hopBack x).1.1).2.1 := by rw [a]
  obtain ⟨v,T,d,e,j,m,l,f,s⟩ := t h l w₁ o z g
  obtain ⟨r₀,r₁⟩ := s y
  rw [record_result r₀]
  refine ⟨v,T,d,e,j,m,l,f,r₀,rfl,r₁,fun i => ?_⟩
  obtain ⟨b,k⟩ := r (c.surface (p.run (c.pack tips roots)).1.1) i.val
  have b₁ := b.trans (f.inspect_eq a o i)
  exact ⟨b₁,(congrArg (Reserve.Strand.scalar i.val) b₁).trans
    (Reserve.Strand.read_scalar w.next.root.lit i),k.trans (Nat.mul_le_mul_left _ f.query_limit)⟩

end NR53.Front.Look.ScanEnv
