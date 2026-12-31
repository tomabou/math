import NR53.BriarOutput
import NR53.WispResult

/-! Add a routing-table pass on exactly the returned frontier. -/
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

abbrev SurfaceOut (F : Type) := RecordOut F × Shears F

def withRoutes (p : Code F (Packet F) (SurfaceOut F))
    (b : Code F (Drawer F × Ids) Reserve.Strand.Routes) :=
  p.seq (.pair .id (.seq .fst (.seq (.pair (.seq .fst (.seq .snd .fst))
    (.seq .snd (.seq .fst .fst))) b)))

theorem withRoutes_run (p : Code F (Packet F) (SurfaceOut F))
    (b : Code F (Drawer F × Ids) Reserve.Strand.Routes) (z : Packet F) :
    let a := p.run z
    let v := b.run (a.1.1.1.2.1,a.1.1.2.1.1)
    (withRoutes p b).run z = ((a.1,v.1),a.2+v.2) := by
  simp only [withRoutes,Code.run,zero_add]

/-! Edited order, shears and next representatives with the joint potential estimate. -/
theorem sparse_labels (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (Packet F) ((RecordOut F × Shears F) × Reserve.Strand.Routes))
      (read : Code F ((Drawer F × Mem ℕ) × ℕ) (ℕ × ℕ)) (C M K L : ℕ), 0 < C ∧
    ∀ {n : ℕ} {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
      {x : Cabinet F} {P : H → FamilyOut F (Fin n)} {w : Look R x P}
      {c : w.ScanEnv} {tips : Mem ℕ} {roots : Ids}
      (h : Opening c tips roots), roots.1 ≤ w.openingRoots.card →
      c.chart = litData (hopBack x).1.1 → logFactor n ≤ c.β →
      n ≤ 2^c.height → c.tree.1.2+4*n ≤ OrderTree.limit c.height →
      ∀ y : Look w.peel.hubs (hopBack x) w.peel.parts,
      let o := p.run (c.pack tips roots)
      let z := o.1.1.1.1
      let s := z.1.1
      ∃ v T t e j m l, Scanned h.beginAt s v T t e j m l ∧
        z.2 = (c.drawer s,c.bestList s) ∧ Funded c y v C M K z.1.2.1 s o.2 ∧
        RoutesFor w y c.chart.2.1 o.1.2 ∧ ShearsFor y o.1.1.2 ∧ o.1.1.1.2.1 = c.changesAt s roots ∧ Flips w.ranksIn y.ranksIn o.1.1.1.2.2 ∧
        y.Memorized (w.nextOrder y v) c.award (c.slim s) ∧
        y.PeakPins c.award (c.slim s) (c.selectedPins s) ∧
        ∀ i : Fin n, let a := read.run (z.2,i.val)
          a.1 = (c.slim s i.val,c.selectedPins s i.val) ∧ a.2 ≤ L*c.speed := by
  obtain ⟨p,r,C,M,K,L,pos,t⟩ := sparse_shears F
  obtain ⟨b,D₁,v⟩ := routes_program F
  refine ⟨withRoutes p b,r,C,M+D₁,K+D₁,L,pos,?_⟩
  intro n U H _ D R x P w c tips roots h l a o z k y
  obtain ⟨d,T,t₁,t₂,j,m,f,q,e,A,u₀,u,v₀,r₀,n₀,B⟩ := t h l a o z k y
  dsimp only
  rw [withRoutes_run,e,u]
  let s := (p.run (c.pack tips roots)).1.1.1.1.1
  obtain ⟨d₁,d₂⟩ := v (c.drawer s) (c.changesAt s roots).1
  have g := A.more y l (q.item_charge y o roots d₂)
  exact ⟨d,T,t₁,t₂,j,m,f,q,rfl,g,d₁.symm ▸ q.routes_for y a o h.list l,u₀,rfl,
    v₀,r₀,n₀,by rw [← e];exact B⟩

end NR53.Front.Look.ScanEnv
