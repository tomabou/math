import NR15.Root.Contract
import NR15.Run.Find

/-! Numerical stacks of pending demands. Extensional contents leave
duplicates legal. During union we copy only demands of the lighter
component. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS
open NR53 NR15.Run Finset
variable {F I X Y : Type} [Field F] [DecidableEq F] [DecidableEq I]
  {i j : I} {S T : Finset I} {e : I → ℕ}

theorem payScan {ι : Type*} {T : ι → ℝ} {a : ι → X} {f : (X × ℕ) × Y → Y}
    {n : X → ℕ} {s : X → Y} (fn : Fixed F n) (fs : Fixed F s) (ff : Fixed F f)
    (b : Budget T) (c : ∀ i, (n (a i):ℝ) ≤ T i) :
    Paid F a (fun i => scan (s (a i)) (fun j v => f ((a i,j),v)) (n (a i))) T := by
  refine Paid.loop (s:=fun i => scan (s (a i)) (fun j v => f ((a i,j),v)))
    b (U:=fun _ => 1) (fun _ => le_rfl) 1 (by simpa using c)
    (fn.paid _ b) (fs.paid _ b) ?_
  exact ff.paid _ (fun _ => le_rfl)

abbrev Stack := ℕ × Mem ℕ
namespace Stack
variable {x y : Stack} {h : ℕ}

def zero : Stack := (0,fun _ => 0)
def push (x : Stack) (h : ℕ) : Stack := (x.1+1,store x.2 x.1 h)
def pop (x : Stack) : Stack := (x.1-1,x.2)
def top (x : Stack) := x.2 (x.1-1)
def put (x y : Stack) (k : ℕ) := scan x (fun j v => push v (y.2 j)) k
def cat (x y : Stack) := put x y y.1
def Names (e : I → ℕ) (x : Stack) (S : Finset I) :=
  (range x.1).image x.2 = S.image e

theorem empty (e : I → ℕ) : Names e zero ∅ := by simp [Names,zero]

theorem Names.push (m : Names e x S) (i : I) :
    Names e (Stack.push x (e i)) (insert i S) := by
  unfold Names at *
  simp only [Stack.push,range_add_one,image_insert,store_same]
  congr 1
  refine Eq.trans (image_congr ?_) m
  intro j k
  exact store_other _ _ (mem_range.mp k).ne

theorem Names.head (m : Names e x S) (p : 0 < x.1) :
    ∃ i ∈ S, e i = top x := by
  rw [← mem_image,← m]
  exact mem_image.mpr ⟨_,mem_range.mpr (by omega : x.1-1 < x.1),rfl⟩

theorem Names.zero (m : Names e x S) (p : x.1 = 0) : S = ∅ := by
  apply eq_empty_of_forall_notMem
  intro i s
  have h : e i ∈ (range x.1).image x.2 := m.symm ▸ mem_image_of_mem _ s
  simp [p] at h

theorem Names.tail (m : Names e x S) (p : 0 < x.1) (f : Function.Injective e)
    (a : e i = top x) :
    ∃ T, Names e (pop x) T ∧ S = insert i T := by
  let T := S.filter fun j => e j ∈ (range (x.1-1)).image x.2
  have u : (range (x.1-1)).image x.2 ⊆ S.image e := by
    rw [← m]
    exact image_mono _ (range_mono (Nat.sub_le x.1 1))
  have h : Names e (pop x) T := by
    apply Subset.antisymm
    · intro j k
      obtain ⟨l,y,rfl⟩ := mem_image.mp (u k)
      exact mem_image_of_mem _ (mem_filter.mpr ⟨y,k⟩)
    exact fun _ k => by obtain ⟨_,v,rfl⟩ := mem_image.mp k; exact (mem_filter.mp v).2
  refine ⟨T,h,Finset.image_injective f ?_⟩
  unfold Names pop at *
  rw [← m,image_insert,← h,a]
  have r : range x.1 = insert (x.1-1) (range (x.1-1)) := by rw [← range_add_one,Nat.sub_add_cancel p]
  exact (congrArg (image x.2) r).trans (image_insert ..)

@[simp] theorem put_len (x y : Stack) (k : ℕ) : (put x y k).1 = x.1+k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

@[simp] theorem cat_len (x y : Stack) : (cat x y).1 = x.1+y.1 := put_len ..

theorem put_range (x y : Stack) (k : ℕ) :
    (range (put x y k).1).image (put x y k).2 =
      (range x.1).image x.2 ∪ (range k).image y.2 := by
  induction k with
  | zero => simp [put,scan]
  | succ k ih =>
    have p : put x y (k+1) = push (put x y k) (y.2 k) := rfl
    rw [p]; simp only [push,range_add_one,image_insert,store_same,union_insert]
    congr 1
    refine Eq.trans (image_congr ?_) ih
    intro j t
    exact store_other _ _ (mem_range.mp t).ne

theorem Names.cat (m : Names e x S) (n : Names e y T) :
    Names e (Stack.cat x y) (S ∪ T) := by
  unfold Names Stack.cat at *
  rw [put_range,m,n,image_union]

def Cat : Row (Stack × Stack) Stack :=
  fun x y t => y = cat x.1 x.2 ∧ 1 ≤ t ∧ (x.2.1:ℝ) ≤ t

theorem bill : Bill F Cat := by
  apply Bill.uniform
  intro I a b T h
  have p := Fixed.var (F:=F) (X:=Stack × Stack)
  let f := fun z : ((Stack × Stack) × ℕ) × Stack => push z.2 (z.1.1.2.2 z.1.2)
  exact (payScan p.snd.fst p.fst (show Fixed F f by unfold f; circuit)
    (fun i => (h i).2.1) (a:=a) (fun i => (h i).2.2)).congr (fun i => (h i).1.symm)

end Stack
end NR15.Root.DNS
