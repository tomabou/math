import NR53.TileCore
import NR53.WideLabShortPaths

/-! Intersecting postorder supports respect their heavy chain completion order. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Contacts.Remap.Trail
open Finset Nested PartialMove Grove
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {x : Work F} {w : Grove} {U V : Grid F} {σ : ℝ}
  {i j k a b c p q l m n d r u t o : ℕ}

section

theorem top_le (s : w.Sound) (l : i ≤ j) (b : j < w.count)
    (u : t ∈ w.area i) (v : t ∈ w.area j) : w.tops i ≤ w.tops j := by
  have a := s.picked (l.trans_lt b)
  have p := s.picked b
  rcases le_total (w.tops i) j with h|h
  · exact h.trans p.1
  have y := s.up h a.2.1 v (a.2.2.2 u)
  have k : w.level j ≤ w.level (w.tops i) :=
    Nat.log_mono_right (card_le_card y)
  have g : w.level i ≤ w.level j := Nat.log_mono_right (card_le_card (s.up l b u v))
  exact s.maximal b a.2.1 y (le_antisymm k (a.2.2.1.ge.trans g))

theorem separate (s : w.Sound) (l : i ≤ j) (b : j < w.count)
    (h : w.tops j < w.tops i) : Disjoint (w.area i) (w.area j) :=
  disjoint_left.mpr fun _ a v => h.not_ge (top_le s l b a v)

abbrev grove (x : Work F) := x.1.shape

structure Legal (x : Work F) : Prop where
  order : (grove x).Sound
  size : x.d ≤ x.width
  place : ∀ i < x.width, x.pos i = i
  row : ∀ i < x.width, x.side i = true → i < x.d
  quiet : ∀ k < x.count, ∀ i < x.width, i ∉ (grove x).area k → x.factors k i = 0

namespace Legal
variable (g : Legal x)
include g

theorem member (a : k < x.count) : x.pin k ∈ (grove x).area k := Runs.has a g.order

theorem bound (a : k < x.count) : x.pin k < x.width :=
  mem_range.mp (mem_filter.mp (g.member a)).1

theorem op (a : k < x.count) :
    x.tasks k = if x.side (x.pin k) then byRow (x.pin k) (x.factors k) (fun _ => 1)
      else byCol (x.pin k) (fun _ => 1) (x.factors k) := by
  rw [Work.tasks,tab_in _ _ a,Work.item,g.place _ (g.bound a)]

end Legal

end

/-! Nested consecutive uses have zero aggregate outside their last mask. -/
section
open Postorder.Split
variable {B : Table}

def Quiet (x : Work F) := ∀ o < x.count, ∀ i < x.width,
  i ∉ (grove x).area o → x.1.1.2.2 o i = 0

theorem quiet_book (g : Runs.Valid x B) (z : Quiet x) (h : k < B.1)
    (v : i < x.width) (q : i ∉ (grove (Runs.fold x B)).area k) :
    (Pages.sums x.1 (cut B (k+1)) i).2 = (Pages.sums x.1 (cut B k) i).2 := by
  rw [grove,Runs.mask h (g.blocks.room h)] at q
  have a (t) (l : cut B k ≤ t) (u : t ≤ cut B (k+1)) :
      (Pages.sums x.1 t i).2 = (Pages.sums x.1 (cut B k) i).2 := by
    induction t,l using Nat.le_induction with
    | base => rfl
    | succ t l ih =>
      have r : t < x.count := lt_of_lt_of_le u (g.blocks.upper h)
      have p : t ≤ Runs.tip B k := Nat.le_sub_one_of_lt u
      have b : Runs.tip B k < cut B (k+1) := (g.blocks.next h).le
      have y := z t r i v (fun f => q (g.nested h l p b f))
      have w := Pages.at_next (x:=x.1) r ⟨i,v⟩
      change Pages.sums x.1 (t+1) i = (_, (Pages.sums x.1 t i).2 + x.1.1.2.2 t i) at w
      rw [w,y,add_zero]
      exact ih (by omega)
  exact a _ (g.blocks.step _ h).le le_rfl

theorem legal_fold (g : Runs.Valid x B) (z : Quiet x) : Legal (Runs.fold x B) := by
  refine ⟨g.folded,g.size,g.pos,g.row,?_⟩
  intro k h i v q
  change k < B.1 at h
  change i < x.width at v
  have n : i ≠ (Runs.fold x B).pin k := fun e =>
    q (e.symm ▸ Runs.has h g.folded)
  have p : i ≠ Runs.rankAt x B k := by rwa [Runs.pin h] at n
  have a := quiet_book g z h v q
  rw [Work.factors,tab_in _ _ (lt_of_lt_of_le v (Runs.fold x B).wide),Work.coeff]
  have l : (Runs.fold x B).label i = i := g.label i v
  rw [l,ite_eq_right n]
  change (0:F) - rectangle B.1 x.width (Runs.vector (Runs.logbook x B)) k i = 0
  rw [rectangle_in _ h v]
  simp only [Runs.vector,Runs.logbook,ite_eq_right p,a,sub_self]

end

/-! Shears on disjoint supports commute in every matrix entry. -/
namespace Legal
variable (g : Legal x)

include g

theorem frozen (a : k < x.count) (hi : i < x.width) (hj : j < x.width)
    (li : i ∉ (grove x).area k) (lj : j ∉ (grove x).area k) (U : Grid F) :
    change (x.tasks k) U i j = U i j := by
  rw [g.op a]
  split
  · simp [row_eq,g.quiet k a i hi li]
  simp [col_eq,g.quiet k a j hj lj]

theorem commute (a : k < x.count) (b : l < x.count)
    (u : Disjoint ((grove x).area k) ((grove x).area l)) (U : Grid F) :
    change (x.tasks k) (change (x.tasks l) U) = change (x.tasks l) (change (x.tasks k) U) := by
  have h : x.factors l (x.pin k) = 0 :=
    g.quiet _ b _ (g.bound a) (disjoint_left.mp u (g.member a))
  have r : x.factors k (x.pin l) = 0 :=
    g.quiet _ a _ (g.bound b) (disjoint_left.mp u.symm (g.member b))
  funext i j
  rw [g.op a,g.op b]
  split <;> split <;> simp only [row_eq,col_eq,h,r] <;> ring

theorem restriction (a : k < x.count)
    (e : U i j = V i j) (f : U (x.pin k) j = V (x.pin k) j)
    (v : U i (x.pin k) = V i (x.pin k)) :
    change (x.tasks k) U i j = change (x.tasks k) V i j := by
  rw [g.op a]
  split
  · rw [row_eq,row_eq,e,f]
  rw [col_eq,col_eq,e,v]

end Legal

/-! Completed chains and a prefix of the current chain in the original order. -/
def pending (w : Grove) (k q t : ℕ) :=
  w.tops t < k ∨ (w.tops t = k ∧ t < q)

instance (w : Grove) (k q t : ℕ) : Decidable (pending w k q t) := by
  unfold pending
  infer_instance

def partialAt (x : Work F) (k q : ℕ) : ℕ → Grid F
  | 0 => x.view
  | t+1 => if pending (grove x) k q t then change (x.tasks t) (partialAt x k q t)
             else partialAt x k q t

def deck (x : Work F) (k q : ℕ) := partialAt x k q x.count
def before (x : Work F) (k : ℕ) := deck x k 0

theorem agree (x : Work F) {b c : ℕ} (u : ∀ j < n,
    pending (grove x) k q j ↔ pending (grove x) b c j) :
    partialAt x k q n = partialAt x b c n := by
  induction n with
  | zero => rfl
  | succ n e =>
    simp only [partialAt,u _ (Nat.lt_succ_self _),e (fun i t => u i (Nat.lt_succ_of_lt t))]

theorem empty (x : Work F) : before x 0 = x.view := by
  suffices ∀ n, partialAt x 0 0 n = x.view from this _
  intro n
  induction n <;> simp_all [partialAt,pending]

theorem at_end (x : Work F) (k : ℕ) : deck x k x.count = before x (k+1) := by
  apply agree
  intro j h
  unfold pending
  omega

theorem on_span (x : Work F) (h : q ≤ n) (e : ∀ j, q ≤ j → j < n → (grove x).tops j ≠ k) :
    deck x k q = deck x k n := by
  apply agree
  intro j _
  unfold pending
  by_cases z : (grove x).tops j = k
  · have t : ¬ (q ≤ j ∧ j < n) := fun u => e _ u.1 u.2 z
    omega
  simp [z]

theorem full (g : Legal x) : before x x.count = x.atStep x.count := by
  suffices ∀ n ≤ x.count, partialAt x x.count 0 n = x.atStep n from this _ le_rfl
  intro n a
  induction n with
  | zero => rfl
  | succ n u =>
    have p : pending (grove x) x.count 0 n := .inl (g.order.picked a).2.1
    rw [partialAt,ite_eq_left p,u (Nat.le_of_lt a)]
    rfl

/-! Insert a chain slot across later disjoint supports. -/
theorem insert_step (g : Legal x) (a : q < n) (u : n ≤ x.count)
    (b : (grove x).tops q = k) :
    partialAt x k (q+1) n = change (x.tasks q) (partialAt x k q n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ a) with e|l
    · subst n
      have f : partialAt x k (q+1) q = partialAt x k q q := by
        apply agree
        intro j h
        simp [pending,h,h.trans (Nat.lt_succ_self _)]
      rw [partialAt,partialAt,ite_eq_left (show pending (grove x) k (q+1) q from
        .inr ⟨b,Nat.lt_succ_self _⟩),ite_eq_right (by simp [pending,b]),f]
    have h : pending (grove x) k (q+1) n ↔ (grove x).tops n < k := by simp [pending,l.not_ge]
    have h' : pending (grove x) k q n ↔ (grove x).tops n < k := by simp [pending,l.not_gt]
    simp only [partialAt,h,h',ih l (Nat.le_of_lt u)]
    split
    next z =>
      have d := separate g.order l.le u (z.trans_eq b.symm)
      exact g.commute u (l.trans u) d.symm _
    rfl

theorem deck_step (g : Legal x) (a : q < x.count) (b : (grove x).tops q = k) :
    deck x k (q+1) = change (x.tasks q) (deck x k q) :=
  insert_step g a le_rfl b

def choices (x : Work F) (k : ℕ) := (grove x).chain k
abbrev length (x : Work F) (k : ℕ) := (choices x k).len
abbrev step (x : Work F) (k : ℕ) := (choices x k).slot

def localOps (x : Work F) (k : ℕ) :=
  tab (Work.idle F) (length x k) (fun i => x.tasks (step x k i))

theorem local_op (x : Work F) (a : p < length x k) :
    localOps x k p = x.tasks (step x k p) :=
  tab_in (Work.idle F) _ a

end NR53.Contacts.Remap.Trail
