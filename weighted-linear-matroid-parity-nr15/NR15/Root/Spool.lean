import NR15.Root.ComponentsLow

/-! Materializing the edges emanating from a sparse layer. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Layers
open NR53 NR15.Run Finset RangeCheck
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ} {χ : I → Bool}
  {a n b : ℕ} {i j : I} {S T C A B : Finset I}
  {δ E : I → Finset I} {r : Mem ℕ}

abbrev Spool := ℕ × Mem (ℕ × ℕ)
namespace Spool
variable {z : Spool} {x : Stack} {p : Mem Stack} {v : ℕ × ℕ}

def ends (z : Spool) := (range z.1).image z.2
def zero : Spool := (0,fun _ => (0,0))
def push (z : Spool) (v : ℕ × ℕ) : Spool := (z.1+1,store z.2 z.1 v)
def emit (z : Spool) (u : ℕ) (x : Stack) :=
  scan z (fun j w => push w (u,x.2 j))
def extend (z : Spool) (u : ℕ) (x : Stack) := emit z u x x.1
def flatten (x : Stack) (p : Mem Stack) :=
  scan zero (fun i z => extend z (x.2 i) (p (x.2 i)))
def form (x : Stack) (p : Mem Stack) := flatten x p x.1
def edgeSet (e : I → ℕ) (E : I → Finset I) (T : Finset I) :=
  T.biUnion fun i => (E i).image fun j => (e i,e j)

theorem mem_edgeSet : v ∈ edgeSet e E T ↔ ∃ i ∈ T, ∃ j ∈ E i, (e i,e j) = v := by
  simp [edgeSet]

@[simp] theorem ends_push (z : Spool) (v : ℕ × ℕ) : ends (push z v) = insert v (ends z) := by
  simp only [ends,push,range_add_one,image_insert,store_same]
  congr 1
  exact image_congr fun _ m => store_other _ _ (mem_range.mp m).ne

theorem emit_eq (z : Spool) (u : ℕ) (x : Stack) (n : ℕ) :
    (emit z u x n).1 = z.1+n ∧
    ends (emit z u x n) = ends z ∪ ((range n).image x.2).image (Prod.mk u) := by
  induction n with
  | zero => simp [emit,scan]
  | succ n h =>
    rw [show emit z u x (n+1) = push (emit z u x n) (u,x.2 n) from rfl]
    refine ⟨congrArg Nat.succ h.1,?_⟩
    rw [ends_push,h.2,range_add_one,image_insert,image_insert,union_insert]

theorem flatten_eq (x : Stack) (p : Mem Stack) (n : ℕ) :
    (flatten x p n).1 = ∑ j ∈ range n, (p (x.2 j)).1 ∧
    ends (flatten x p n) =
      ((range n).image x.2).biUnion (fun k => (support (p k)).image (Prod.mk k)) := by
  induction n with
  | zero => simp [flatten,zero,scan,ends]
  | succ n h =>
    change (emit (flatten x p n) (x.2 n) (p (x.2 n)) (p (x.2 n)).1).1 = _ ∧ _
    have q := emit_eq (flatten x p n) (x.2 n) (p (x.2 n)) (p (x.2 n)).1
    rw [q.1,h.1,sum_range_succ]
    refine ⟨rfl,?_⟩
    change ends (emit (flatten x p n) (x.2 n) (p (x.2 n)) (p (x.2 n)).1) = _
    rw [q.2,h.2,range_add_one,image_insert]
    ext k; simp [support]; grind

theorem form_correct (m : Stack.Lists x (T.image e)) (g : Function.Injective e)
    (d : ∀ i ∈ T, Stack.Names e (p (e i)) (E i)) :
    (form x p).1 = ∑ i ∈ T, (p (e i)).1 ∧ ends (form x p) = edgeSet e E T := by
  obtain ⟨s,t⟩ := flatten_eq x p x.1
  unfold form
  rw [s,t,m.sum (fun k => (p k).1),sum_image g.injOn]
  refine ⟨rfl,?_⟩
  rw [show (range x.1).image x.2 = T.image e from m.1]
  ext v
  rw [mem_biUnion,mem_edgeSet]
  constructor
  · rintro ⟨k,u,n⟩
    obtain ⟨i,y,rfl⟩ := mem_image.mp u
    rw [show support (p (e i)) = (E i).image e from d _ y,image_image] at n
    exact ⟨_,y,mem_image.mp n⟩
  rintro ⟨i,y,q⟩
  refine ⟨_,mem_image_of_mem _ y,?_⟩
  rw [show support (p (e i)) = (E i).image e from d _ y,image_image]
  exact mem_image.mpr q

def Expand : Row (Spool × ℕ × Stack) Spool := fun z w t =>
  1 ≤ t ∧ (z.2.2.1:ℝ) ≤ t ∧ w = extend z.1 z.2.1 z.2.2

theorem pay_expand : Bill F Expand := by
  apply Bill.uniform
  intro I a b T h
  let f := fun z : ((Spool × ℕ × Stack) × ℕ) × Spool =>
    push z.2 (z.1.1.2.1,z.1.1.2.2.2 z.1.2)
  exact (payScan (n:=fun x : Spool × ℕ × Stack => x.2.2.1) (by circuit)
    (s:=Prod.fst) (by circuit) (show Fixed F f by unfold f; circuit)
    (a:=a) (fun i => (h i).1) (fun i => (h i).2.1)).congr
      (fun i => (h i).2.2.symm)

def part (z : ((Stack × Mem Stack) × ℕ) × Spool) :=
  (z.2,z.1.1.1.2 z.1.2,z.1.1.2 (z.1.1.1.2 z.1.2))

def Form : Row (Stack × Mem Stack) Spool :=
  Pass (fun x => x.1.1) (fun _ => zero) (fun x => Expand (part x))

theorem pay : Bill F Form :=
  pay_pass (by circuit) (by circuit)
    (pay_once pay_expand part (by circuit) (fun h => ⟨h.1,h⟩))

theorem run (x : Stack) (p : Mem Stack) :
    Form (x,p) (form x p) (1+x.1+(form x p).1) := by
  refine ⟨by rw [add_assoc]; exact le_add_of_nonneg_right (by positivity),flatten x p,fun i => 1+((p (x.2 i)).1:ℝ),rfl,rfl,?_,?_⟩
  · intro i _
    have h : 1 ≤ 1 + ((p (x.2 i)).1:ℝ) := by simp
    exact ⟨h,h,le_add_of_nonneg_left zero_le_one,rfl⟩
  rw [form,(flatten_eq ..).1]
  simp [sum_add_distrib]

end Spool
end NR15.Root.DNS.Layers
