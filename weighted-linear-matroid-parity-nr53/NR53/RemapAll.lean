import NR53.RemapData
import NR53.PostData
import NR53.TraceSeen
import NR53.TraceColor
import NR53.TraceWalk

/-! Covers and earliest common nodes agree with the archived time semantics even in the presence of repeated masks. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Contacts.Remap
open Finset Nested Postorder PartialMove Elim

section
variable {F : Type} [Field F] [DecidableEq F] {x : Work F}
  {o a b m n : ℕ} {D : Grid F}
open Wedge Wedge.Spin Skew
variable {I : Type} [Fintype I] [DecidableEq I] {e : I ≃ Fin x.width}
  {i j k : I} {L : Set I} {K A H : Form F (I → F)} {g : ℕ → Form F (I → F)}
  {v : I → F} {α : Wedge.Spin.Structure I} {P₀ : FamilyOut F I} {r : Bool}
  {A₀ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {π p s : I → ℤ}
namespace Work

abbrev file (x : Work F) (e : I ≃ Fin x.width) := x.1.archive e

theorem covered (h : o < x.count) :
    x.1.shape.covers o (e i).val ↔ (x.file e).zone o i := by
  have l : o < x.1.shape.count := h
  rw [Grove.covers,or_iff_right l.ne,and_iff_right l]
  exact Postorder.in_mask h e i

theorem listed (l : x.label a = (e i).val) (d : a < x.span) :
    x.1.shape.ListsAxis x.marks a (e i).val := by
  intro m b
  rw [marks,tab_in _ _ (show m < x.size from Nat.lt_of_lt_of_le b x.before),
    tab_in _ _ d,visible,l]
  rcases eq_or_lt_of_le (show m ≤ x.count from Nat.le_of_lt_succ b) with rfl|t
  · simp only [Nat.lt_irrefl,↓reduceIte,true_iff]
    exact .inl rfl
  rw [ite_eq_left t,covered t]
  rfl

theorem seen_iff (f : x.1.shape.First a (e i).val (e k).val) (d : o ≤ x.count) :
    (x.file e).Seen o i k ↔ a < o := by
  constructor
  · rintro ⟨b,l,u,v⟩
    exact (f.minimal ((covered (l.trans_le d)).mpr u) ((covered (l.trans_le d)).mpr v)).trans_lt l
  intro t
  exact ⟨a,t,(covered (t.trans_le d)).mp f.left,(covered (t.trans_le d)).mp f.right⟩

end Work
end

/-! Reserve a fresh final level for the root. Padded entries do not interfere with the earliest read. -/
section
variable {F : Type} [Field F] [DecidableEq F] {x : Work F}
  {o a b i j k : ℕ} {D : Grid F}
namespace Work

theorem grade_before (e : o < x.count) : x.grades o = x.1.shape.level o := by
  rw [grades,store_other _ _ e.ne,Grove.levels]
  exact tab_in _ _ e

theorem grade_end (x : Work F) : x.grades x.count = x.root := store_same _ _ _

theorem low (x : Work F) (o : ℕ) : x.1.shape.level o < x.root := by
  rw [root,logFactor,show 2*x.span+2 = (x.span+1)*2 by omega,
    Nat.log_mul_base (by decide) (by omega)]
  exact Nat.lt_succ_of_le (Nat.log_mono_right
    ((Grove.area_le _ _).trans (x.wide.trans (Nat.le_succ _))))

theorem ranks (d : x.1.shape.Sound) : Grove.Ranks x.input x.1.shape := by
  refine ⟨d,x.before,?_,?_⟩
  · intro k e
    change x.grades k < x.root+1
    rcases eq_or_lt_of_le (show k ≤ x.count from e) with rfl|v
    · rw [grade_end];exact Nat.lt_succ_self _
    rw [grade_before v]
    exact (x.low _).trans (Nat.lt_succ_self _)
  · intro a h k e t
    change x.grades a = x.grades k at t
    rw [grade_before h] at t
    rcases eq_or_lt_of_le (show k ≤ x.count from e) with rfl|v
    · rw [grade_end] at t
      exact ((x.low _).ne t).elim
    rw [grade_before v] at t
    exact ⟨v,t⟩

theorem ready (q : ∀ o < x.count, x.pos (x.pin o) < x.span) : Batch.Ready x.input := by
  refine ⟨x.pos_size,x.long,?_⟩
  intro k _
  rw [zero_add]
  change (x.tasks k).1.1 < x.span ∧ (x.tasks k).2.1 < x.span
  have l := x.pos_size.trans_le x.long
  rw [tasks]
  rcases lt_or_ge k x.count with h|h
  · rw [tab_in _ _ h,item]
    split
    · exact ⟨l,q _ h⟩
    exact ⟨q _ h,l⟩
  rw [tab_out _ _ h]
  exact ⟨l,l⟩

end Work
end

/-! An address table need only be bijective on the retained axes. The row prefix encodes the side. -/
section
variable {F : Type} [Field F] [DecidableEq F] {x : Work F}
  {o a b m n : ℕ} {D : Grid F}
open Wedge Wedge.Spin Skew
variable {I : Type} [Fintype I] [DecidableEq I] {e : I ≃ Fin x.width}
  {i j k : I} {L : Set I} {K A H : Form F (I → F)} {g : ℕ → Form F (I → F)}
  {v : I → F} {α : Spin.Structure I} {P₀ : FamilyOut F I} {r : Bool}
  {A₀ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {π p s : I → ℤ}
namespace Work

section

abbrev loc (x : Work F) (e : I ≃ Fin x.width) (i : I) := x.pos (e i).val
abbrev bit (x : Work F) (e : I ≃ Fin x.width) (i : I) := x.side (e i).val
def color (x : Work F) (e : I ≃ Fin x.width) (i : I) : ℤ := if x.bit e i then 1 else -1

structure Placed (x : Work F) (e : I ≃ Fin x.width) (L : Set I) : Prop where
  address : ∀ i ∈ L, x.loc e i < x.width
  back : ∀ i ∈ L, x.label (x.loc e i) = (e i).val
  row : ∀ i ∈ L, x.loc e i < x.d ↔ x.bit e i = true

namespace Placed
variable (z : x.Placed e L)
include z

theorem small (a : i ∈ L) : x.loc e i < x.span :=
  (z.address i a).trans_le x.wide

theorem early (a : i ∈ L) (b : x.bit e i = true) : x.loc e i < x.size :=
  ((z.row i a).mpr b).trans_le x.rows

theorem axis (a : i ∈ L) : x.1.shape.ListsAxis x.marks (x.loc e i) (e i).val :=
  listed (z.back _ a) (z.small a)

theorem scalar (d : o < x.count) (q : x.pin o = (e j).val) (a : i ∈ L) :
    x.factors o (x.loc e i) = -offset j ((x.file e).col o) i := by
  have t : (x.file e).col o i = x.1.1.2.2 o (e i).val :=
    rectangle_in x.1.1.2.2 d (e i).isLt
  have w : (e i).val = (e j).val ↔ j = i := by
    exact ⟨fun y => (e.injective (Fin.ext y)).symm,fun y => by rw [y]⟩
  rw [factors,tab_in _ _ (z.small a),coeff,z.back _ a,q,offset,t,neg_sub]
  simp only [w,Skew.axis,Pi.single_apply]

end Placed

end

/-! Derive the bounds, active pin and homogeneous side of each actual rectangular update from the postorder archive. -/
structure Guide (x : Work F) (e : I ≃ Fin x.width) (L : Set I) : Prop extends Placed x e L where
  sound : x.1.shape.Sound
  active : ∀ o < x.count, ∃ j ∈ L, x.pin o = (e j).val ∧ (x.file e).col o j = 1 ∧
    ∀ i, offset j ((x.file e).col o) i ≠ 0 → x.bit e j = x.bit e i

theorem guide (z : x.Placed e L)
    (t : Taped (x.file e).Known r 0 α π p (x.color e) P₀ A₀)
    (c : x.count = α.nodes) (f : α.zone ⊆ L) : x.Guide e L := by
  constructor
  · exact z
  · apply Postorder.sound (e:=e) (L:=α.zone)
    have u := t.span
    rw [zero_add,← c] at u
    exact u
  intro o d
  obtain ⟨j,h,q,w,u⟩ := t.colors (Nat.zero_le o) (by rw [zero_add,← c]; exact d)
  refine ⟨j,f h,q,w,fun i v => ?_⟩
  by_cases g : i = j
  · rw [g]
  have m : (x.file e).col o i ≠ 0 := by
    intro b
    exact v (by simp [offset,b,Skew.axis,Ne.symm g])
  have k := (u _ m).2
  cases a : x.bit e j <;> cases b : x.bit e i <;> simp [color,a,b] at k ⊢

theorem Guide.ready (z : x.Guide e L) : Batch.Ready x.input := by
  apply Work.ready
  intro o d
  obtain ⟨i,h,q,_⟩ := z.active _ d
  rw [q]
  exact z.toPlaced.small h

def Fits (x : Work F) (e : I ≃ Fin x.width) (L : Set I) (D : Grid F)
    (K : Form F (I → F)) :=
  ∀ i ∈ L, x.bit e i = true → ∀ k ∈ L, D (x.loc e i) (x.loc e k) =
    if x.bit e k then 0 else K.val (Skew.axis F i) (Skew.axis F k)

theorem Placed.initial (z : x.Placed e L)
    (v : ∀ i ∈ L, x.bit e i = true → ∀ k ∈ L, x.bit e k = false →
      x.1.rows (e i).val (e k).val = K.val (Skew.axis F i) (Skew.axis F k)) :
    x.Fits e L x.view K := by
  intro i a b k c
  rw [view,rectangle_in _ (z.early a b) (z.small c),z.back _ a,z.back _ c]
  simp only [z.row _ c]
  split
  · rfl
  next h => exact v _ a b _ c (Bool.eq_false_iff.mpr h)

/-! Each shearing step agrees on retained rows and columns with its rectangular rank-one operation. The row-by-row block stays zero. -/
theorem Guide.step (z : x.Guide e L) (f : x.Fits e L D K)
    (h : o < x.count) (w : (x.file e).Follows g) (m : g o = K) :
    x.Fits e L (PartialMove.change (x.tasks o) D) (g (o+1)) := by
  obtain ⟨j,c,q,u,p⟩ := z.active _ h
  rw [w o h j q u,m]
  intro i a b k d
  rw [tasks,tab_in _ _ h,item,q]
  change PartialMove.change (if x.bit e j then byRow (x.loc e j) (x.factors o) (fun _ => 1)
    else byCol (x.loc e j) (fun _ => 1) (x.factors o)) D _ _ = _
  split
  next v =>
    rw [row_eq,f _ a b _ d,f _ c v _ d,z.toPlaced.scalar h q a]
    split
    · simp
    next r =>
      have t : offset j ((x.file e).col o) k = 0 :=
        Classical.byContradiction fun n => r ((p k n).symm.trans v)
      rw [undone_entry,t]
      ring
  next v =>
    have t : offset j ((x.file e).col o) i = 0 :=
      Classical.byContradiction fun n => v ((p i n).trans b)
    rw [col_eq,f _ a b _ d,f _ a b _ c,z.toPlaced.scalar h q d,ite_eq_right v]
    split
    next t' =>
      have y : offset j ((x.file e).col o) k = 0 :=
        Classical.byContradiction fun n => v ((p k n).trans t')
      simp [y]
    rw [undone_entry,t]
    ring

theorem Guide.run (z : x.Guide e L) (f : x.Fits e L x.view (g 0))
    (w : (x.file e).Follows g) (h : o ≤ x.count) : x.Fits e L (x.atStep o) (g o) := by
  induction o with
  | zero => exact f
  | succ o ih => exact z.step (ih (Nat.le_of_succ_le h)) h w rfl

/-! Sparse postorder reading in the real caller-supplied order, with exact zeros at every nonselected slot. -/
section

theorem Guide.hit (z : x.Guide e L) (f : x.Fits e L x.view (g 0))
    (w : (x.file e).Follows g)
    (u : i ∈ L) (v : x.bit e i = true) (h : k ∈ L)
    (a : x.1.shape.First n (e i).val (e k).val) (o : ℕ) :
    x.result o (x.loc e i) (x.loc e k) =
      if o = n then if x.bit e k then 0 else (g n).val (axis F i) (axis F k) else 0 := by
  have s := (ranks z.sound).read_at z.ready (z.toPlaced.early u v)
    (z.toPlaced.small h) (z.toPlaced.axis u) (z.toPlaced.axis h) a o
  change x.result _ _ _ = if o = n then x.atStep n _ _ else _ at s
  rw [s,z.run f w a.bound i u v k h]

open scoped Classical

def Saved (x : Work F) (e : I ≃ Fin x.width) (L : Set I)
    (o : ℕ) (J : Set I) (A : Form F (I → F)) :=
  ∀ i ∈ L, x.bit e i = true → ∀ k ∈ L,
    x.result o (x.loc e i) (x.loc e k) =
      if x.bit e k then 0 else
        if i ∈ J ∧ k ∈ J then A.val (axis F i) (axis F k) else 0

theorem Guide.saved (z : x.Guide e L) (f : x.Fits e L x.view (g 0))
    (w : (x.file e).Follows g) {J : Set I}
    (b : o ≤ x.count) (t : ∀ i, x.1.shape.covers o (e i).val ↔ i ∈ J)
    (p : (x.file e).Readout g o J A) :
    x.Saved e L o J A := by
  intro i u v k h
  obtain ⟨n,l⟩ := x.1.shape.exists_first (e i).val (e k).val
  rw [z.hit f w u v h l]
  by_cases r : x.bit e k = true
  · simp [r]
  simp only [ite_eq_right r]
  split
  next d =>
    subst o
    have c := (t i).mp l.left
    have y := (t k).mp l.right
    rw [ite_eq_left (And.intro c y),← p i c k y,ite_eq_right ((seen_iff l b).not.mpr (lt_irrefl _))]
  next d =>
    split
    next q =>
      have m := l.minimal ((t _).mpr q.1) ((t _).mpr q.2)
      have a := p i q.1 k q.2
      rw [ite_eq_left ((seen_iff l b).mpr (lt_of_le_of_ne m (Ne.symm d)))] at a
      exact a
    rfl

end

/-! Recover every node form and the root form in caller order from the original leaf grid and normalized columns alone. -/
def Starts (x : Work F) (e : I ≃ Fin x.width) (L : Set I) (K : Form F (I → F)) :=
  ∀ i ∈ L, x.bit e i = true → ∀ k ∈ L, x.bit e k = false →
    x.1.rows (e i).val (e k).val = K.val (axis F i) (axis F k)

theorem all_saved (z : x.Placed e L) (f : α.zone ⊆ L)
    (t : Kept (x.file e).Known r 0 α π p (x.color e) P₀ A₀)
    (c : x.count = α.nodes) (v : x.Starts e L (forestForm H A₀)) (b : Blank α H) :
    Routed (x.file e) (x.Saved e L) r 0 α π p (x.color e) P₀ A₀ ∧
      x.Saved e L x.count Set.univ H := by
  have d := guide z t.taped c f
  obtain ⟨a,g⟩ := t.routes c b
  have u := (x.file e).follows_motion (forestForm H A₀)
  have m : x.Fits e L x.view ((x.file e).motion (forestForm H A₀) 0) := z.initial v
  constructor
  · apply a.map
    intro o h J A y q
    exact d.saved m u h.le (fun i => (covered (x:=x) (e:=e) h).trans (y i)) q
  exact d.saved m u le_rfl (fun i => iff_of_true (.inl rfl) (Set.mem_univ i)) g

end Work
end

end NR53.Contacts.Remap
