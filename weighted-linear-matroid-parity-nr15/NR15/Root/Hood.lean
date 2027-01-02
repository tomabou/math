import NR15.Root.Install

/-! Mutable sparse adjacency, one direction. All names are from
the initial stack; the opposite live set changes under deletions. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.RangeCheck
open NR53 NR15.Run Finset
variable {F : Type} [Field F] [DecidableEq F]
  {A : Grid F} {l u : Stack} {i j n : ℕ} {V : Finset ℕ}

abbrev Hood := Mem Book
def neigh (A : Grid F) (i : ℕ) (V : Finset ℕ) := V.filter fun j => A i j ≠ 0
def Adjacent (A : Grid F) (l : Stack) (m : Hood) (V : Finset ℕ) :=
  ∀ i ∈ support l, Book.Good (m i) (neigh A i V)
def single (A : Grid F) (m : Hood) (j : ℕ) (b : Bool) (i : ℕ) :=
  if A i j = 0 then m i else if b then Book.push (m i) j else Book.erase (m i) j
def modify (A : Grid F) (l : Stack) (m : Hood) (j : ℕ) (b : Bool) :=
  Stack.spread l m (single A m j b)

variable {m : Hood}

theorem emptyAdj (A : Grid F) (l : Stack) :
    Adjacent A l (fun _ => Book.zero) ∅ := by
  exact fun i _ => by simpa [neigh] using Book.empty

theorem Adjacent.grow (p : Adjacent A l m V) (h : j ∉ V) :
    Adjacent A l (modify A l m j true) (insert j V) := by
  intro i e
  rw [modify,Stack.spread_on e]
  by_cases g : A i j = 0
  · simpa [single,g,neigh,filter_insert] using p _ e
  simpa [single,g,neigh,filter_insert] using (p _ e).push (i:=j) (by simp [neigh,h])

theorem Adjacent.shrink (p : Adjacent A l m V) (h : j ∈ V) :
    Adjacent A l (modify A l m j false) (V.erase j) := by
  intro i e
  rw [modify,Stack.spread_on e]
  have q : neigh A i (V.erase j) = (neigh A i V).erase j := by
    ext k
    simp [neigh,and_assoc]
  rw [q]
  by_cases g : A i j = 0
  · rw [erase_eq_of_notMem (by simp [neigh,g] : j ∉ neigh A i V)]
    simpa [single,g] using p _ e
  simpa [single,g] using (p _ e).drop (i:=j) (by simp [neigh,h,g])

abbrev EditHood (F : Type) := (Grid F × Stack) × Hood × ℕ × Bool
def Alter : Row (EditHood F) Hood := fun x y t =>
  1 ≤ t ∧ (x.1.2.1:ℝ) ≤ t ∧ y = modify x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2

theorem paid_alter : Bill F (Alter (F:=F)) := by
  apply Bill.uniform
  intro I a b T h
  let y := fun z : EditHood F × ℕ =>
    single z.1.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2 z.2
  have d : Budget T := fun i => (h i).1
  exact (Stack.pay_spread (g:=y) (by unfold y; circuit)
    (l:=fun x => x.1.2) (by circuit) (b:=fun x => x.2.1) (by circuit)
    d (a:=a) (fun i => (h i).2.1)).congr (fun i => (h i).2.2.symm)

def contacts (A : Grid F) (l u : Stack) (k : ℕ) :=
  scan (fun _ => Book.zero) (fun i y => modify A l y (u.2 i) true) k

theorem contacts_adj (A : Grid F) (l : Stack) (d : Stack.Lists u V) (h : i ≤ u.1) :
    Adjacent A l (contacts A l u i) (support (u.front i)) := by
  induction i with
  | zero =>
    rw [show support (u.front 0) = ∅ by simp [Stack.front,support]]
    exact emptyAdj _ _
  | succ i ih =>
    rw [Stack.front_succ]
    exact (ih (by omega)).grow (d.fresh (by omega))

def make (x : (Init F × ℕ) × Hood) : EditHood F :=
  (x.1.1.1,x.2,x.1.1.2.2 x.1.2,true)

def Draw : Row (Init F) Hood := Pass (fun x => x.2.1) (fun _ _ => Book.zero)
  (fun x => Alter (make x))

theorem pay_draw : Bill F (Draw (F:=F)) :=
  pay_pass (by circuit) (by circuit)
    (pay_once paid_alter make (by circuit) fun h => ⟨h.1,h⟩)

theorem draw (A : Grid F) (l u : Stack) (n : ℕ) :
    Draw ((A,l),u) (contacts A l u u.1) (price n l.1 u.1) := by
  refine ⟨by simp [price]; positivity,contacts A l u,fun _ => ↑(charge n l.1),rfl,rfl,?_,?_⟩
  · intro i d
    refine ⟨charge_pos _ _,charge_pos _ _,?_,rfl⟩
    exact Nat.cast_le.mpr (((Nat.le_succ _).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))).trans (Nat.le_succ _))
  simp [price]

end NR15.Root.DNS.RangeCheck
