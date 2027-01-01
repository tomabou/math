import FastLDMI.DTree.Dynamic

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}
/-! # Pending updates on enumerated slot sets

The stack representation and invariant are those of Arms.Finish.
Gathering a column, clearing a mask and flushing a batch now use
the dynamically enumerated ranges of this particular node.
-/

open Arms.Dag Blocking MM Arms.Finish
namespace Buffer

variable [DecidableEq K] {A : LDMI.Mat V K} {s N : Finset V} {x y : V}
    {b : ℕ} {g₀ : MM.Kernels} {ε S T' C D : ℝ} {P : Pack V K}

def blank (d : Index V) : Result (Finset V) :=
  let m := Index.fill d false (fun _ => ⟨false,steps [.write]⟩)
  ⟨Emit.bits m.value,m.cost+steps [.read,.jump,.write]⟩

theorem blank_spec (d : Index V) :
    (blank d).value = ∅ ∧ (blank d).cost ≤ 11+8*d.len := by
  obtain ⟨x,z⟩ := Index.fill_spec d false (fun _ => ⟨false,steps [.write]⟩) (fun _ => false)
    (fun _ => rfl) (n := 1) (fun _ => le_rfl)
  constructor
  · ext i;simp [blank,x]
  simp only [blank,steps,List.length_cons,List.length_nil] at *
  omega

def start (d : Index V) (A : LDMI.Mat V K) : Result (Pack V K) :=
  let q := blank d
  ⟨⟨A,q.value,[],0⟩,q.cost+steps [.read,.jump,.read,.write,.write,.write,.write]⟩

omit [Field K] [DecidableEq K] in
theorem start_ok (d : Index V) (A : LDMI.Mat V K) :
    (start d A).value = Pack.plain A ∧ (start d A).cost ≤ 18+8*d.len := by
  obtain ⟨e,t⟩ := blank_spec d
  simp only [start,Pack.plain,e,steps,List.length_cons,List.length_nil]
  exact ⟨trivial,by omega⟩

def gather (d : Index V) (P : Pack V K) (x : V) :=
  Index.fill d 0 (P.coordinate x)

omit [Fintype V] [DecidableEq K] in
theorem gather_ok (d : Index V) (P : Pack V K) (x : V) :
    (gather d P x).value = LDMI.col P.current x ∧
    (gather d P x).cost ≤ 8+(23+26*P.patches.length)*d.len := by
  have p := Index.fill_spec d 0 (P.coordinate x) (LDMI.col P.current x) (fun _ => rfl)
    (n := 16+26*P.patches.length) (by
      intro i;simp only [Pack.coordinate,entry_cost,steps,List.length_cons,List.length_nil];omega)
  refine ⟨p.1,?_⟩
  rw [gather]
  exact p.2.trans (by apply le_of_eq;ring)

def push (d : Index V) (P : Pack V K) (x y : V) : Result (Pack V K) :=
  let f := gather d P x
  let t := gather d P y
  let s := entry P.base x y P.patches
  let patch : Patch V K := ⟨f.value,t.value,s.value⁻¹⟩
  ⟨⟨P.base,insert x (insert y P.mask),patch :: P.patches,P.count+1⟩,
    f.cost+t.cost+s.cost+steps [.read,.read,.read,.jump,.read,.read,.read,.jump,.read,
      .read,.read,.read,.jump,.read,.mul,.write,.write,.write,.read,.read,.write,.write,
      .read,.read,.write,.write,.read,.add,.write,.write,.write,.write]⟩

omit [Fintype V] [DecidableEq K] in
theorem current_push (d : Index V) (P : Pack V K) (x y : V) :
    (push d P x y).value.current = LDMI.pivot P.current x y := by
  simp only [push,(gather_ok d P x).1,(gather_ok d P y).1]
  rfl

omit [Fintype V] [DecidableEq K] in
theorem push_cost (d : Index V) (P : Pack V K) (x y : V) (p : P.patches.length < b) :
    (push d P x y).cost ≤ 200*(d.len+1)*b := by
  have f := (gather_ok d P x).2
  have t := (gather_ok d P y).2
  simp only [push,entry_cost,steps,List.length_cons,List.length_nil]
  nlinarith [Nat.mul_le_mul_left d.len p.le]

omit [DecidableEq K] in
theorem push_good (d : Index V) (r : Good P (insert x s)) (y₁ : y ∈ s)
    (x₁ : x ∉ s) (e : Edge P.current x y) :
    Good (push d P x y).value (s.erase y) := by
  have o : x ∉ P.mask := fun w => disjoint_left.mp r.free w (mem_insert_self _ _)
  have t : y ∉ P.mask := fun w => disjoint_left.mp r.free w (mem_insert_of_mem y₁)
  have c := r.now.ne e
  have j : P.mask ∆ ({x,y} : Finset V) = insert x (insert y P.mask) := by
    rw [xor_union]
    · ext i;simp
    exact disjoint_left.mpr (fun i w a => by
      rcases mem_insert.mp a with rfl|b
      · exact o w
      exact t (mem_singleton.mp b ▸ w))
  refine ⟨r.base,?_,?_,congrArg Nat.succ r.count,?_,?_⟩
  · rw [current_push];exact r.now.pivot _ _
  · rw [current_push]
    have w := r.pivot.comp (pivot_correct r.now e)
    rw [j] at w
    exact w
  · change (insert x (insert y P.mask)).card = 2*(P.patches.length+1)
    rw [card_insert_of_notMem (by simp [c,o]),card_insert_of_notMem t,r.size]
    omega
  change Disjoint (insert x (insert y P.mask)) (s.erase y)
  rw [disjoint_insert_left,disjoint_insert_left]
  exact ⟨fun w => x₁ (mem_erase.mp w).2,notMem_erase _ _,
    r.free.mono_right ((erase_subset _ _).trans (subset_insert _ _))⟩
def flush (d : Index V) (g₀ : Kernels) (b : ℕ) (P : Pack V K) : Result (Pack V K) :=
  if P.count < b then
    ⟨P,steps [.read,.read,.jump,.read,.write]⟩
  else
    let m := Index.run g₀ d P.base P.mask
    let q := start d m.value.2
    ⟨q.value,m.cost+q.cost+steps [.read,.read,.jump,.read,.read,.read,.read,.read,
      .jump,.read,.read,.read,.jump,.read,.write]⟩

def advance (d : Index V) (g₀ : Kernels) (b : ℕ) (P : Pack V K) (x y : V) : Result (Pack V K) :=
  let t := push d P x y
  let w := flush d g₀ b t.value
  ⟨w.value,t.cost+w.cost+steps [.read,.read,.read,.read,.jump,.read,.read,.read,.read,.jump,.write]⟩

theorem refresh_le (h : MM.Realizes g₀ ε S T' C D) (d : Index V)
    (r : Good P N) (z : P.patches.length = b) :
    let m := Index.run g₀ d P.base P.mask
    m.value.2 = P.current ∧ (m.cost : ℝ) ≤ refresh C D ε d.len b := by
  obtain ⟨o,t⟩ := Index.run_spec h d P.base P.mask
  refine ⟨unique r.base r.now r.pivot (o.swap (o.regular.mpr r.regular)), t.trans ?_⟩
  rw [refresh,r.size,z]
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) (Blocking.AxisPivot.rate_pos h).le

theorem flush_ok (h : MM.Realizes g₀ ε S T' C D) (d : Index V)
    (r : Good P N) (a : 0 < b) (c : P.patches.length ≤ b) :
    let t := flush d g₀ b P
    Arms.Finish.Ready t.value N b ∧ t.value.current = P.current ∧
    ∃ f : ℕ, f*b+t.value.patches.length = P.patches.length ∧
      (t.cost : ℝ) ≤ ((40*(d.len+1) : ℕ):ℝ) + f*refresh C D ε d.len b := by
  simp only [flush,r.count]
  split
  next v =>
    exact ⟨⟨r,v⟩,rfl,0,by simp,by simp [steps];linarith⟩
  next v =>
    have e := Nat.le_antisymm c (le_of_not_gt v)
    obtain ⟨o,p⟩ := refresh_le h d r e
    obtain ⟨j,k⟩ := start_ok d (Index.run g₀ d P.base P.mask).value.2
    rw [o] at j k
    simp only [o,j]
    refine ⟨initial r.now _ a,rfl,1,by simp [Pack.plain,e],?_⟩
    have l : ((start d P.current).cost : ℝ) ≤ ((18+8*d.len:ℕ):ℝ) := by exact_mod_cast k
    simp only [steps,List.length_cons,List.length_nil]
    push_cast at l ⊢
    linarith

theorem advance_ok (h : MM.Realizes g₀ ε S T' C D) (d : Index V)
    (u : Arms.Finish.Ready P (insert x s) b) (z : y ∈ s) (v : x ∉ s)
    (e : Edge P.current x y) :
    let t := advance d g₀ b P x y
    Arms.Finish.Ready t.value (s.erase y) b ∧ t.value.current = LDMI.pivot P.current x y ∧
    ∃ f : ℕ, f*b+t.value.patches.length = P.patches.length+1 ∧
      (t.cost : ℝ) ≤ ((300*(d.len+1)*b : ℕ):ℝ) + f*refresh C D ε d.len b := by
  have a : 0 < b := Nat.zero_lt_of_lt u.short
  have s₁ : (push d P x y).value.patches.length = P.patches.length+1 := rfl
  obtain ⟨w,j,f,k,t⟩ := flush_ok h d (push_good d u.toGood z v e) a
    (by rw [s₁]; exact u.short)
  refine ⟨w,j.trans (current_push d _ x y),f,k.trans s₁,?_⟩
  have m : (((push d P x y).cost + 40*(d.len+1) + 11 : ℕ):ℝ) ≤
      ((300*(d.len+1)*b : ℕ):ℝ) := by
    exact_mod_cast (show (push d P x y).cost + 40*(d.len+1) + 11 ≤ 300*(d.len+1)*b from by
      nlinarith [push_cost d P x y u.short,Nat.mul_le_mul_left d.len a])
  simp only [advance,steps,List.length_cons,List.length_nil]
  push_cast at m t ⊢
  linarith

end Buffer

end
end FastLDMI.DTree
