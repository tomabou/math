import NR53.OuzelRead
import NR53.SandpiperLight
import NR53.InitLabCold
import NR53.MurreTop
import NR53.NeedleOut
import NR53.FrostBucket

/-! At an opening axis the actual source pin and number of prior pops coincide with the two keys attached to that cell during initialization. -/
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
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
open Phys.Uncut Phys.Reader.Collect Reserve.Borders
variable {ds : List Alarm.Record} {d₈ : Alarm.Record} {ρ₀ : Fin n → ℕ}
  {level₀ steps₀ dim₀ D₆ : ℕ} {base₀ : Mem ℕ} {T₀ : Finset ℕ}
  {v₇ : Continuation F} {al : Alert F} {x₀ : Cabinet F}
  {alerts : Mem (Alert F)} {p₀ : ScanPlan} {a₀ : Mem (Continuation F)}
open Reserve.Strand
variable {π₆ : Alarm.Plan} {r₁ s₁ : Mem F} {u₆ : Shears F}
  {v₈ : Continuation F} {b₅ : Reserve.Shelf} {z₆ : Finset (Fin n)}
open Archive.Wide Initial
variable {pops pins : Mem ℕ} {d roots : Ids} {mask : Mem Bool}
  {B : Basket} {s : Archive.Wide.Seed F}
  {y : Look w.peel.hubs (hopBack x) w.peel.parts}
  {a₁ : Filing} {raw : Mem (Pile F)}

structure Releases (w : Look R x P) (d : Ids) : Prop where
  small : ∀ i, occurs d i → i < n
  opens : ∀ i : Fin n, occurs d i.val → w.opening (w.parts.ofAxis i)
  every : ∀ i : Fin n, i ∈ splitting w ∪ w.ejected → occurs d i.val

theorem opens_of_effect (h : i ∈ splitting w ∪ w.ejected) :
    w.opening (w.parts.ofAxis i) := by
  rcases mem_union.mp h with r|r
  · exact (opening_self w _).mp (root_of_change r)
  by_contra e
  apply (mem_filter.mp r).2
  rw [← w.registered.scale,scaleBack,ite_eq_right (mt (w.flags i).mp e)]

theorem old_key (g : ColdRows w x₀ pops) (o : w.opening (w.parts.ofAxis i))
    (e : j+1 = (x.2 i.val).2.1) :
    Archive.Wide.previous (thin x₀) i.val j = (w.guide.stage.pin i).val ∧
    Archive.Wide.offset (thin x₀) i.val j = pops (w.guide.stage.pin i).val := by
  have h : w.guide.stage.level i ≠ 2 := by have := w.shortening i o; omega
  refine ⟨?_,?_⟩
  · change (if j+1 = (x₀.2 i.val).2.1 then x₀.1.1.1.1.2.1 i.val
      else ((x₀.2 i.val).2.2 (j+1)).2.1) = _
    have a : (x.2 i.val).2.1 = (x₀.2 i.val).2.1 ↔ pops (w.guide.stage.pin i).val = 0 := by
      have := g.height i h
      omega
    rw [e,if_congr a rfl rfl]
    exact (g.pin i h).symm
  · rw [Archive.Wide.offset,e]
    exact g.count i h

theorem old_top (g : ColdRows w x₀ pops) (o : w.opening (w.parts.ofAxis i))
    (e : j+1 = (x.2 i.val).2.1) :
    (((thin x₀).2 i.val).2.2 j).2.1 = (w.childHub i).val ∧
    (((thin x₀).2 i.val).2.2 j).2.2.1 = w.peel.coeff i := by
  have h : w.guide.stage.level i ≠ 2 := by have := w.shortening i o; omega
  have a := opening_child o
  have b := old_coeff w i o
  rw [Pile.top,g.cells i h,← e,Nat.add_sub_cancel] at a b
  exact ⟨a,b⟩

/-! The index covers every pin change and every nonzero inverse shear. Entries outside the opening groups are removed by the Archive.Wide.gate. -/
theorem in_bucket (p : Primitive s n (thin x₀).2) (g : ColdRows w x₀ pops)
    (h : i ∈ splitting w ∪ w.ejected) :
    occurs (prepareKeys s.1.1 (thin x₀) (w.guide.stage.pin i).val
      (pops (w.guide.stage.pin i).val)) i.val := by
  have o := opens_of_effect h
  let j := (x.2 i.val).2.1 - 1
  have e : j+1 = (x.2 i.val).2.1 := Nat.sub_add_cancel (opening_height w i o)
  have a : w.guide.stage.level i ≠ 2 := by have := w.shortening i o; omega
  have l : j < ((thin x₀).2 i.val).2.1 := by
    change j < (x₀.2 i.val).2.1
    have := g.height i a
    omega
  obtain ⟨f,q⟩ := old_key g o e
  rw [← q,← f]
  refine keys_has (p.cell i.val i.isLt j l).1 ?_
  by_contra v
  obtain ⟨u,r,b⟩ := p.ordinary i.isLt l v
  obtain ⟨v₁,v₂⟩ := old_top g o e
  rw [Archive.Wide.previous,ite_eq_right u.ne] at f
  rcases mem_union.mp h with t|t
  · exact (mem_filter.mp t).2 (Fin.ext (f.symm.trans (r.symm.trans v₁)))
  exact (mem_filter.mp t).2 (v₂.symm.trans b)

theorem releases_ok (p : Primitive s n (thin x₀).2) (g : ColdRows w x₀ pops)
    (u : ∀ i : Fin n, pins i.val = (w.guide.stage.pin i).val)
    (v : Header w mask) (q : Log.Listed roots w.openingRoots) :
    Releases w (Archive.Wide.release ((prepareKeys s.1.1 (thin x₀),pops),(n,pins,mask),roots)).1 := by
  have h := (drain_complete (prepareKeys s.1.1 (thin x₀)) pops (Archive.Wide.gate n pins mask) roots).2.2
  have a (i : Fin n) : Archive.Wide.gate n pins mask i.val = true ↔ w.opening (w.parts.ofAxis i) := by
    rw [Archive.Wide.gate,ite_eq_left i.isLt,u,v,opening_self]
  refine ⟨?_,fun i e => (a i).mp ((h i.val).mp e).2,?_⟩
  · intro i e
    have f := ((h i).mp e).2
    by_contra y
    simp [Archive.Wide.gate,y] at f
  intro i e
  have r := opens_of_effect e
  exact (h _).mpr ⟨⟨_,(q _).mp ((opening_self w _).mpr r),in_bucket p g e⟩,(a i).mpr r⟩

end NR53.Front.Look.ScanEnv
