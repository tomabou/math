import NR53.PrintSync
import NR53.LedgerCore

/-! The initial matching has the same two axes at every real pair on the board and in the old forest. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
open Finset Matrix Skew Skew.Hubs Wedge Front
variable {F : Type} [Field F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {g : ↥S → Fin n} {i j : ↥S} {M : ℕ}
variable [DecidableEq F] {live : Mem Bool}
open Phys
variable {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
open scoped symmDiff
variable {V Y : Selection p} {Z : Selection r} {x : Fin n}
variable {a : Layout p S n} {π : Fin n → ℤ}
open Ordinary
variable {l : Answer} {o : Switch}
open Phase
variable {d : ℕ} {side : Fin n → Bool}
variable {N : Family F (Fin n) (Name p S)} {B : Hubs N (Name p S)}
  {e : LocalAxes J S ≃ Fin r} {place : End p S → Fin n}
  {y : Ordinary.Key F} {b : Mem ℕ} {Y : Mat F r p}

open Packing

theorem initial_sync (q : SignedChart Y e w L B place f y.1)
    (g : Twin (layout (original q.toPhysical w L)) (Front.paint n (start (seed y) 0).1.1)) :
    InSync (layout (original q.toPhysical w L)) N.B (Front.paint n (start (seed y) 0).1.1)
      (install y) := by
  refine ⟨?_,?_,g⟩
  · ext i j
    exact (Flip.init q.layout).read i j
  · exact congrArg signs (funext (Flip.init q.layout).color)

set_option maxHeartbeats 1200000 in
theorem genuine_init {x : Launch.Task F} {c : Fin x.1.pairs → ℤ} (a : Launch.Starts x c) :
    let u := Launch.current x (Launch.prepare x)
    Genuine x.1.matrix x.1.weight u.dual u.chosen u.live (Launch.prepare x).1
      (fieldAt x) (prepareLedger x.1.pairs (fieldAt x)) := by
  obtain ⟨f,t⟩ := Legs.correct (Launch.data x) (Launch.start x).dual a.pos (fun i => rfl) a.weak
  have h := (Legs.initial_correct (Launch.data x) (Launch.start x).dual a.pos (fun i => rfl) a.weak).1
  let s := Legs.solved (Launch.data x)
  have valid : Valid s := (same_completed f.plane _ _).mpr h.basis
  obtain ⟨o⟩ := valid.order
  have p := Order.physical s.1 o valid
  let u := (Legs.beginTable (Launch.data x)).2.1
  let v := (Legs.beginTable (Launch.data x)).2.2
  have w := signed_price (x:=(post s u v).1) f t h p o.place.surjective (o.flat _).input (o.pivot_cost u v)
  have a₁ := light_init a
  have z (i : ↥(singles s)) :=
    (o.slot i).trans (congrArg Fin.val (p.tip_slot (.inr i)).symm)
  have e := standard (y:=post s u v) (b:=pairTips s) w z
    o.pair_tip (same_completed f.plane) h.basis
    (show Masks s.2 (s.1.decode s.2.1) (singles s) from
      ⟨fun i => by simp [Input.decode],fun i => by simp [singles]⟩)
  intro j
  refine Genuine.same (L:=(Launch.start x).dual) ?_ rfl
  refine ⟨a₁,e.1,_,_,_,_,e.2.1,e.2.2,
    indexed_seed (y:=post s u v) (b:=pairTips s) w z o.pair_tip a₁,initial_sync w ?_⟩
  intro i
  change signs (Flip.first _ (rowCount (roster s))) (o.place (.inl i,false)) =
    signs (Flip.first _ (rowCount (roster s))) (o.place (.inl i,true))
  simp [signs,Flip.first,Hubs.side,small_mem,Order.place_val,rowCount,leg]
  split_ifs <;> first | rfl | omega

end NR53.Branched
