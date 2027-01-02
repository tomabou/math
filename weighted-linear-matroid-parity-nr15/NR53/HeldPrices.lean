import NR53.HeldRay
import NR53.FixedLogic

/-! Two-term direction queries use four bounded entries of the underlying table. This also gives entry access to an entire transformed matrix without building that matrix. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Held
open Finset Windows.Pending
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j h r s t w c : ℕ} {B A : Grid F}

section
variable {x : I → X} {rows cols : I → ℕ} {A₀ : I → Grid F}
  {T₀ : I → ℝ} {z : X → Board F} {g : X → Grid F}
variable {a b : X → Ray F} {L R : X → Basis F} {d e : X → Offset F}
  {u v : X → Mem ℕ} {q y : X → Mem ℤ} {i j : X → ℕ}

theorem fixed_mix {y z : X → F} (u : Fixed F a) (v : Fixed F y) (w : Fixed F z) :
    Fixed F (fun i => mix (a i) (y i) (z i)) :=
  (u.snd.fst.mul v).add (u.snd.snd.mul w)

theorem Cells.probe_paid (v : Cells x rows cols A₀ T)
    (s : Fixed F a) (t : Fixed F b) (e : ∀ i, In (rows i) (a (x i)))
    (g : ∀ i, In (cols i) (b (x i))) :
    Paid F x (fun i => probe (A₀ i) (a (x i)) (b (x i))) T := by
  have p := v.get s.fst.fst t.fst.fst (fun i => (e i).1) (fun i => (g i).1)
  have r := v.get s.fst.fst t.fst.snd (fun i => (e i).1) (fun i => (g i).2)
  have h := v.get s.fst.snd t.fst.fst (fun i => (e i).2) (fun i => (g i).1)
  have l := v.get s.fst.snd t.fst.snd (fun i => (e i).2) (fun i => (g i).2)
  have m := Fixed.var (F:=F) (X:=X × (F × F) × F × F)
  have f := m.fst.seq t
  exact (Paid.input.pair ((p.pair r).pair (h.pair l))).thenFixed
    (fixed_mix (m.fst.seq s) (fixed_mix f m.snd.fst.fst m.snd.fst.snd)
      (fixed_mix f m.snd.snd.fst m.snd.snd.snd)) v.budget

theorem Cells.indexed (v : Cells x rows cols A₀ T) :
    Cells (fun j : Address rows cols => (x j.1,j.2.1.val,j.2.2.val))
      (fun j => rows j.1) (fun j => cols j.1) (fun j => A₀ j.1) (fun j => T j.1) :=
  Cells.advance (y:=fun j : Address rows cols => (x j.1,j.2.1.val,j.2.2.val))
    (f:=Prod.fst) (v.pull (fun j : Address rows cols => j.1)) Fixed.left

theorem Cells.transform (v : Cells x rows cols A₀ T)
    (l : Fixed F L) (r : Fixed F R)
    (e : ∀ i, Fits (rows i) (L (x i))) (g : ∀ i, Fits (cols i) (R (x i))) :
    Cells x rows cols (fun i => express (A₀ i) (L (x i)) (R (x i))) T := by
  have t := Fixed.var (F:=F) (X:=X × ℕ × ℕ)
  exact ⟨v.budget,v.indexed.probe_paid ((t.fst.seq l).get t.snd.fst)
    ((t.fst.seq r).get t.snd.snd)
    (fun j => e j.1 _ j.2.1.isLt) (fun j => g j.1 _ j.2.2.isLt)⟩

end

/-! Simultaneous opening, including its mixed term. A source of a cancellation is always fixed. Zero offsets may use the identity reference. -/
section
variable {d e : Offset F} {L R : Basis F} {a b : Ray F}

structure FixedSources (n : ℕ) (d : Offset F) : Prop where
  inside : ∀ i < n, (d i).1 < n
  pivot : ∀ i < n, (d (d i).1).2 = 0

def after (B : Grid F) (d e : Offset F) := express B (bend d) (bend e)
def previous (A : Grid F) (d e : Offset F) := express A (back d) (back e)

theorem FixedSources.reverse (q : FixedSources n d) : Fits n (back d) :=
  fun _ h => ⟨h,q.inside _ h⟩

theorem after_at :
    after B d e i j = B i j + (d i).2*B (d i).1 j +
      (e j).2*B i (e j).1 + (d i).2*(e j).2*B (d i).1 (e j).1 := probe_tilt

/-! P.26.1 exterior price inequalities. Moving to a cheaper pivot preserves a negative sum. At equality only corrections between equal-price axes can contribute. These statements use the old partition. -/
section
variable {u v : Mem ℕ} {q y : Mem ℤ}

/-! P26.4 uses the input partition immediately after opening. The coarser labels enter the proof for a query between distinct final groups, but never replace the input labels in the numerical probe. -/
section

def gate (B : Grid F) (u v : Mem ℕ) (q y : Mem ℤ) : Grid F := fun i j =>
  if u i = v j then 0 else if q i + y j = 0 then B i j else 0

variable {g : Mem ℕ}

end

/-! One-sided tests at the point where the old pivot is released. A prior active parent is unchanged. A newly inserted outside direction can be a combination of two axes with the same price. -/

def challenge (q y : Mem ℤ) (A : Grid F) (e : Offset F) (a : Ray F) (j : ℕ) :=
  if q a.1.1 + y j = 0 then probe A a (back e j) else 0

end

end

/-! Evaluate the price and part tests with individual index reads and comparisons. Computing equality sums is done in the weight sort. -/
section
variable {x : I → X} {rows cols : I → ℕ} {A₀ : I → Grid F}
  {T₀ : I → ℝ} {z : X → Board F} {g : X → Grid F}
variable {a b : X → Ray F} {L R : X → Basis F} {d e : X → Offset F}
  {u v : X → Mem ℕ} {q y : X → Mem ℤ} {i j : X → ℕ}

theorem fixed_site (m : Fixed F i) :
    Fixed F (fun x => (site (i x) : Ray F)) :=
  (m.pair m).pair ((Fixed.lit 1).pair (.lit 0))

theorem fixed_back (h : Fixed F d) (m : Fixed F i) :
    Fixed F (fun x => back (d x) (i x)) :=
  (m.pair (h.get m).fst).pair ((Fixed.lit 1).pair ((Fixed.lit 0).sub (h.get m).snd))

theorem Cells.gated (h : Cells x rows cols A₀ T) (r : Fixed F u) (s : Fixed F v)
    (m : Fixed F q) (n : Fixed F y) :
    Cells x rows cols (fun i => gate (A₀ i) (u (x i)) (v (x i)) (q (x i)) (y (x i))) T := by
  have t := Fixed.var (F:=F) (X:=(X × ℕ × ℕ) × F)
  have z := t.fst.fst
  have i := t.fst.snd.fst
  have j := t.fst.snd.snd
  have p := ((z.seq r).get i).eq ((z.seq s).get j)
  have a := (((z.seq m).get i).plus ((z.seq n).get j)).sameInt (.int 0)
  have l := Fixed.by_test p (Fixed.lit 0) (Fixed.by_test a t.snd (Fixed.lit 0))
  exact ⟨h.budget,(Paid.input.pair h.lookup).thenFixed l (fun j => h.budget j.1)⟩

theorem Cells.previous_paid (h : Cells x rows cols A₀ T)
    (r : Fixed F d) (s : Fixed F e)
    (l : ∀ j, FixedSources (rows j) (d (x j))) (g : ∀ j, FixedSources (cols j) (e (x j))) :
    Cells x rows cols (fun i => previous (A₀ i) (d (x i)) (e (x i))) T := by
  have t := Fixed.var (F:=F) (X:=X × ℕ × ℕ)
  exact ⟨h.budget,h.indexed.probe_paid (fixed_back (t.fst.seq r) t.snd.fst)
    (fixed_back (t.fst.seq s) t.snd.snd)
    (fun j => (l j.1).reverse _ j.2.1.isLt)
    (fun j => (g j.1).reverse _ j.2.2.isLt)⟩

theorem Cells.challenge_paid (h : Cells x rows cols A₀ T) (r : Fixed F a)
    (s : Fixed F j) (m : Fixed F q) (n : Fixed F y) (v : Fixed F e)
    (l : ∀ i, In (rows i) (a (x i))) (g : ∀ i, j (x i) < cols i)
    (f : ∀ i, FixedSources (cols i) (e (x i))) :
    Paid F x (fun i => challenge (q (x i)) (y (x i)) (A₀ i) (e (x i)) (a (x i)) (j (x i))) T := by
  have b := h.probe_paid r (fixed_back v s) l (fun i => (f i).reverse _ (g i))
  have z := ((m.get r.fst.fst).plus (n.get s)).sameInt (.int 0)
  have t := Fixed.var (F:=F) (X:=X × F)
  exact (Paid.input.pair b).thenFixed (Fixed.by_test (t.fst.seq z) t.snd (.lit 0)) h.budget

end

end NR53.Held
