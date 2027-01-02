import NR53.BandsWalk
import NR53.BandsPath

/-! View a stack at a specified depth from the root with just one indexed frame read. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Bands.Level
open Finset Matrix Module Skew Skew.Hubs Front Wedge Classical Packing

section
variable {F : Type} [Field F] {n : ℕ} {γ : Fin n → Bool}
  {p s : Fin n → ℤ} {h h' : Fin n → Pile F} {i j : Fin n}
  {L : Set (Fin n)}
  {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {o : H → Prop}
variable {K T V : Set (Fin n)} {k a c : Fin n}
variable [DecidableEq F] {x : Cabinet F} {d e : ℕ}

def depth (x : Cabinet F) (i : ℕ) := (x.2 i).2.1
def label (x : Cabinet F) (i d : ℕ) :=
  if d = 0 then x.1.1.1.1.2.1 i else ((x.2 i).2.2 (depth x i-d)).2.1

def cell (x : Cabinet F) (d : ℕ) (j : Fin n) :=
  {i : Fin n | d ≤ depth x i.val ∧ label x i.val d = j.val}

def past (x : Cabinet F) (d : ℕ) (i : Fin n) := Pile.pop^[d] (x.2 i.val)

theorem past_lower (n : ℕ) (x : Cabinet F) (d : ℕ) :
    past (n:=n) x (d+1) = lower (past x d) :=
  funext fun i => Function.iterate_succ_apply' _ _ (x.2 i.val)

theorem past_depth (x : Cabinet F) (i : Fin n) (d : ℕ) :
    (past x d i).2.1 = depth x i.val-d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [past_lower,lower,Pile.pop]
    change (past x d i).2.1 - 1 = _
    rw [ih,Nat.sub_sub]

theorem past_data (x : Cabinet F) (i : Fin n) (d : ℕ) :
    (past x d i).2.2 = (x.2 i.val).2.2 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [past_lower]
    exact ih

theorem next_label (x : Cabinet F) (i : Fin n) (d : ℕ) :
    (Pile.top (past x d i)).2.1 = label x i.val (d+1) := by
  rw [Pile.top,past_data,past_depth,Nat.sub_sub]
  rfl

theorem children :
    childAt (past x d) L k = {i ∈ L | label x i.val (d+1) = k.val} := by
  ext i
  simp only [childAt,Set.mem_ofPred_eq,next_label]

theorem step (t : Tree γ (past x d) L j) (u : i ∈ L) (v : d+1 ≤ depth x i.val) :
    (∀ a ∈ L, d+1 ≤ depth x a.val) ∧ ∀ a ∈ L, label x a.val (d+1) < n := by
  have w : 0 < (past x d i).2.1 := by rw [past_depth];omega
  cases t with
  | flat _ _ l => exact ((l i u).not_gt w).elim
  | more _ _ r e =>
    refine ⟨fun a l => ?_,fun a l => ?_⟩
    · have y := r a l
      rw [past_depth] at y
      omega
    · rw [← next_label x a]
      exact e a l

def Own (x : Cabinet F) (n : ℕ) := ∀ i : Fin n,
  x.1.1.1.1.2.1 i.val = (currentPin n x i).val

theorem own (m : InputOK R x.1.1.1.1) : Own x n := by
  intro i
  rw [(printed m).1,m.hub]
  rfl

def row (x : Cabinet F) (n : ℕ) := side (small n x.1.1.1.1.1.2)
def region (n : ℕ) (x : Cabinet F) (i : Fin n) :=
  {a | currentPin n x a = currentPin n x i}

structure Layer (n : ℕ) (x : Cabinet F) (d : ℕ) : Prop where
  valid : ∀ i : Fin n, d ≤ depth x i.val → label x i.val d < n
  tree : ∀ j : Fin n, (cell x d j).Nonempty → Tree (row x n) (past x d) (cell x d j) j
  reach : ∀ j : Fin n, (cell x d j).Nonempty →
    ∃ i, ∀ V a, Seen (past x d) (cell x d j) j V a →
      Seen (piles n x) (region n x i) (currentPin n x i) V a

end

/-! Equal labels select exactly one subtree at every absolute depth, even when the heights of different axes differ. -/
section
variable {F : Type} [Field F] {n : ℕ} {γ : Fin n → Bool}
  {h h' : Fin n → Pile F} {i j : Fin n}
  {L : Set (Fin n)}
  {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {o : H → Prop}
variable {K T V : Set (Fin n)} {k a c : Fin n}
variable [DecidableEq F] {x : Cabinet F} {d e : ℕ}

theorem first_cell (w : Own x n) (u : i ∈ cell x 0 j) :
    currentPin n x i = j ∧ cell x 0 j = region n x i := by
  have r : currentPin n x i = j := Fin.ext ((w i).symm.trans u.2)
  refine ⟨r,?_⟩
  ext a
  simp only [cell,region,Set.mem_ofPred_eq,zero_le,true_and,label,ite_true,w a,r,Fin.val_inj]

theorem first (w : Own x n) (t : Ordered n x) : Layer n x 0 := by
  refine ⟨fun i _ => (w i).trans_lt (currentPin n x i).isLt,?_,?_⟩
  · rintro j ⟨i,u⟩
    obtain ⟨rfl,r⟩ := first_cell w u
    rw [r]
    exact t i
  rintro j ⟨i,u⟩
  obtain ⟨rfl,r⟩ := first_cell w u
  rw [r]
  exact ⟨i,fun _ _ a => a⟩

theorem separate (e : i ∈ cell x d j) (b : i ∈ cell x d k) : j = k :=
  Fin.ext (e.2.symm.trans b.2)

namespace Layer
variable (p : Layer n x d)
include p

theorem covers (i : Fin n) (u : d ≤ depth x i.val) : ∃ j, i ∈ cell x d j :=
  ⟨⟨_,p.valid i u⟩,u,rfl⟩

theorem coming (u : i ∈ cell x d j) (v : d+1 ≤ depth x i.val) :
    (∀ a ∈ cell x d j, 0 < (past x d a).2.1) ∧ ∀ a ∈ cell x d j, label x a.val (d+1) < n := by
  have y := step (p.tree _ ⟨_,u⟩) u v
  refine ⟨fun a g => ?_,y.2⟩
  rw [past_depth]
  exact Nat.sub_pos_of_lt (y.1 _ g)

theorem unique (u : i ∈ cell x d j) (v : i ∈ cell x (d+1) k) : k ∈ cell x d j := by
  have a := (p.coming u v.1).1
  have w : i ∈ childAt (past x d) (cell x d j) k := by rw [children];exact ⟨u,v.2⟩
  exact ((p.tree _ ⟨_,u⟩).down ⟨i,w⟩ a).here.1

theorem part (u : i ∈ cell x d j) (v : i ∈ cell x (d+1) k) :
    cell x (d+1) k = childAt (past x d) (cell x d j) k := by
  rw [children]
  ext a
  constructor
  · intro e
    obtain ⟨l,f⟩ := p.covers a (Nat.le_of_succ_le e.1)
    have y := separate (p.unique u v) (p.unique f e)
    subst l
    exact ⟨f,e.2⟩
  · rintro ⟨y,g⟩
    exact ⟨(step (p.tree _ ⟨_,u⟩) u v.1).1 a y,g⟩

theorem next : Layer n x (d+1) := by
  refine ⟨?_,?_,?_⟩
  · intro i u
    obtain ⟨j,w⟩ := p.covers i (Nat.le_of_succ_le u)
    exact (p.coming w u).2 i w
  · rintro k ⟨i,u⟩
    obtain ⟨j,w⟩ := p.covers i (Nat.le_of_succ_le u.1)
    have t := (p.coming w u.1).1
    rw [past_lower,p.part w u]
    exact (p.tree _ ⟨_,w⟩).down ⟨i,by rw [← p.part w u];exact u⟩ t
  rintro k ⟨i,u⟩
  obtain ⟨j,w⟩ := p.covers i (Nat.le_of_succ_le u.1)
  obtain ⟨a,e⟩ := p.reach j ⟨i,w⟩
  rw [past_lower,p.part w u]
  exact ⟨a,fun _ _ y => e _ _ (.child (p.coming w u.1).1 ⟨i,by rw [← p.part w u];exact u⟩ y)⟩

end Layer

theorem layers (w : Own x n) (t : Ordered n x) (d : ℕ) : Layer n x d := by
  induction d with
  | zero => exact first w t
  | succ _ u => exact u.next

end

end NR53.Phys.Bands.Level
