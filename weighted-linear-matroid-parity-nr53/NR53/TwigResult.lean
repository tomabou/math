import NR53.TwigExact
import NR53.TwigWire

/-! The parent oracle has the same run for the value and the time bound. -/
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

theorem read_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (Drawer F × ℕ) ℕ) (C : ℕ), ∀ z i,
      (p.run (z,i)).1 = Reserve.Strand.savedAt z i ∧ (p.run (z,i)).2 ≤ C*queryRate z.1 := by
  let a := Paid.input (F:=F) (a:=id (α:=Drawer F × ℕ)) (T:=fun z => (queryRate z.1.1:ℝ))
  obtain ⟨p,C,t⟩ := paid_savedAt a.fst a.snd (fun _ => le_rfl)
  exact ⟨p,C,fun z i => ⟨(t (z,i)).1,by exact_mod_cast
    (show ((p.run (z,i)).2:ℝ) ≤ C*(queryRate z.1:ℝ) from (t (z,i)).2)⟩⟩

/-! One sparse scan returns its physical state, the renewed order and an index of all saved parents. -/
theorem sparse_parents (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (Packet F) (Results F))
      (read : Code F (Drawer F × ℕ) ℕ) (C K L : ℕ), 0 < C ∧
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
        z.1.2 = c.drawer s ∧ Financed c y v C K z.1.1.2.1 s z.2 ∧
        y.Memorized (w.nextOrder y v) c.award (c.parents s) ∧
        ∀ i : Fin n, let a := read.run (z.1.2,i.val)
          a.1 = c.parents s i.val ∧ a.2 ≤ L*c.speed := by
  obtain ⟨p,_,C,_,pos,t⟩ := sparse_index F
  obtain ⟨v,K,e⟩ := entries_program F
  obtain ⟨r,L,g⟩ := read_program F
  refine ⟨addTable p v,r,C,C+K,L,pos,?_⟩
  intro n U H _ D R x P w c tips roots h l a o z k y
  obtain ⟨d,T,t₁,t₂,j,m,f,q,b,u,A,_⟩ := t h l a o z k y
  rw [addTable_run p v (fun z i => (e z i).1) b u]
  let s := (p.run (c.pack tips roots)).1.1.1
  refine ⟨d,T,t₁,t₂,j,m,f,q,rfl,Financed.more y (A.fund y) ?_,q.parents_ok y a o rfl,fun i => ?_⟩
  · exact (e (c.surface s) (c.poolAt s)).2.trans (Nat.mul_le_mul_left K (q.tab_cost y a o))
  exact ⟨(g (c.drawer s) i.val).1.trans (q.exact_parent y a o i),
    (g (c.drawer s) i.val).2.trans (Nat.mul_le_mul_left L q.query_limit)⟩

end NR53.Front.Look.ScanEnv
