import NR53.IndexStack

/-! A new frame consumes one additional slot at the pin. Every slot still visible under it, including dormant slots of other axes, is unchanged. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Packing
open Finset Matrix Skew Skew.Hubs Wedge Wedge.Recover Front Phys
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n p : ℕ} {x y : Cabinet F}
  {M : Finset (Fin n)} {s π : Fin n → ℤ} {i j : Fin n} {h : ℕ} {X : Set (Fin n)}
  {A : Tagged F (Fin n) (Fin p)}
  {U H : Type} [Fintype U] [Fintype H] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n} {k : H}
  {Q : H → Tagged F (Fin n) (Fin p)} {α : Fin n → Fin p → Prop}
  {I : Type*} {T : I → ℝ}
namespace IndexStack
variable {d : IndexStack F}

theorem active_here (l : x.1.1.1.1.1.1 = n) (i : Fin n) :
    (active d x).2.1 i.val = d.2.1 i.val (x.2 i.val).2.1 :=
  tab_in vacantSlot (fun j => d.2.1 j (x.2 j).2.1) (i.isLt.trans_eq l.symm)

theorem write_here (l : x.1.1.1.1.1.1 = n) (i : Fin n) :
    (record d x).2.1 i.val = store (d.2.1 i.val) ((x.2 i.val).2.1+1)
      ((composeAt d x).slots i.val) :=
  tab_in (fun _ => vacantSlot) (fun j => store (d.2.1 j) ((x.2 j).2.1+1)
    ((composeAt d x).slots j)) (i.isLt.trans_eq l.symm)

theorem saved (l : x.1.1.1.1.1.1 = n) (i : Fin n) :
    (record d x).2.1 i.val ((x.2 i.val).2.1+1) = (composeAt d x).slots i.val := by
  rw [write_here l,store,ite_eq_left rfl]

theorem past (l : x.1.1.1.1.1.1 = n) (i : Fin n) (t : h ≤ (x.2 i.val).2.1)
    (a : memory d M s π i h X A) : memory (record d x) M s π i h X A := by
  obtain ⟨Y,y,q,r⟩ := a
  refine ⟨Y,y,q,fun z e => ?_⟩
  rw [write_here l,store,ite_eq_right (show h ≠ _ from by omega)]
  exact (r z e).keep (composeAt d x).keep (composeAt d x).protect

theorem flexible : Flexible s (memory (p:=p) d M s) := by
  intro π i t X A r v a g
  obtain ⟨Y,y,q,u⟩ := a
  refine ⟨Y,y,q,fun z e => ?_⟩
  have same : (↑(node M i X).1 : Set (Fin n)) = X := by ext;simp [node]
  rw [← same] at v g
  exact (u z e).dormant v g

theorem carried (l : x.1.1.1.1.1.1 = n)
    (a : Badged α (memory d M s) R s π (piles n x) (others R f) Q) :
    Badged α (memory (record d x) M s) R s π (piles n x) (others R f) Q :=
  fun k t => (a k t).weaken (fun i _ _ g _ _ _ => past l i g)

end IndexStack

end NR53.Packing
