import NR15.Root.Pass

/-! Constructing and maintaining the interval table from sparse
names, with no assumptions about contiguous identifiers. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.RangeCheck
open NR53 NR15.Run Finset
variable {F : Type} [Field F] [DecidableEq F]
  {A z : Grid F} {l u : Stack} {v t i j d n : ℕ} {x : Atlas F}
  {V : Finset ℕ}

abbrev Action (F : Type) := (Grid F × Stack) × Atlas F × ℕ × ℕ
def climbJob (x : Action F) : Path F :=
  ((edit (tree x.2.1) x.2.2.1 x.2.2.2,x.1),paint x.2.1,x.2.2.1)
def doneEdit (p : Action F) (z : Grid F) : Atlas F :=
  (((climbJob p).1.1,z),if p.2.2.2 = 0 then posAt p.2.1
    else store (posAt p.2.1) (p.2.2.2-1) p.2.2.1)

def Act : Row (Action F) (Atlas F) :=
  fun p y t => ∃ z, Height (climbJob p) z t ∧ y = doneEdit p z

theorem pay_act : Bill F (Act (F:=F)) := by
  apply Bill.uniform
  intro I a b T h
  choose z c q using h
  have d : Budget T := fun i => (c i).1
  have p := ((show Fixed F (climbJob (F:=F)) by circuit).paid a d).seq (paid_height.paid c)
  exact ((Paid.input.pair p).thenFixed (show Fixed F
    (fun x : Action F × Grid F => doneEdit x.1 x.2) by circuit) d).congr
      (fun i => (q i).symm)

theorem do_act (h : i < 2*n) :
    Act ((A,l),x,i,j) (change A l x i j) (charge n l.1) :=
  ⟨_,work _ _ _ _ h,rfl⟩

theorem charge_pos (n k : ℕ) : 1 ≤ (charge n k:ℝ) := by
  exact_mod_cast Nat.succ_pos _

def blankAtlas (B : ℕ) : Atlas F := (((B,fun _ => 0),fun _ _ => 0),fun _ => 0)

def install (A : Grid F) (l u : Stack) (k : ℕ) :=
  scan (blankAtlas (u.1+1)) (fun i y => add A l y (u.1+1+i) (u.2 i)) k

theorem install_prop (A : Grid F) (l : Stack) (d : Stack.Lists u V) (h : i ≤ u.1) :
    let x := install A l u i
    width x = u.1+1 ∧ Loaded A l x (support (u.front i)) ∧
    ∀ j ≥ i, (tree x).2 (u.1+1+j) = 0 := by
  induction i with
  | zero =>
    have e : support (u.front 0) = ∅ := by simp [Stack.front,support]
    rw [e]
    exact ⟨rfl,⟨Nat.succ_pos _,by simp,by simp [install,blankAtlas,scan,tree],
      Consistent.empty (fun _ => rfl)⟩,fun _ _ => rfl⟩
  | succ i ih =>
    obtain ⟨b,p,g⟩ := ih (by omega)
    refine ⟨b,?_,?_⟩
    · rw [Stack.front_succ]
      exact p.add (d.fresh (by omega)) (mem_Ico.mpr (by rw [b]; omega)) (g _ le_rfl)
    intro j m
    change store (tree (install A l u i)).2 (u.1+1+i) (u.2 i+1) (u.1+1+j) = 0
    rw [store_other _ _ (by omega : u.1+1+j ≠ u.1+1+i)]
    exact g _ (by omega)

abbrev Init (F : Type) := (Grid F × Stack) × Stack
def event (x : (Init F × ℕ) × Atlas F) : Action F :=
  (x.1.1.1,x.2,x.1.1.2.1+1+x.1.2,x.1.1.2.2 x.1.2+1)

def Build : Row (Init F) (Atlas F) := Pass (fun x => x.2.1) (fun x => blankAtlas (x.2.1+1))
  (fun x y t => 1 ≤ t ∧ Act (event x) y t)

theorem pay_build : Bill F (Build (F:=F)) :=
  pay_pass (by circuit) (by circuit)
    (pay_once pay_act event (by circuit) fun h => h)

def price (n c b : ℕ) := 1+b*charge n c

theorem build (A : Grid F) (l : Stack) (h : u.1+1 ≤ n) :
    Build ((A,l),u) (install A l u u.1) (price n l.1 u.1) := by
  refine ⟨by simp [price]; positivity,install A l u,fun _ => ↑(charge n l.1),rfl,rfl,?_,?_⟩
  · intro i d
    change i < u.1 at d
    exact ⟨charge_pos _ _,charge_pos _ _,do_act (n:=n) (A:=A) (l:=l) (x:=install A l u i) (i:=u.1+1+i) (j:=u.2 i+1) (by omega)⟩
  simp [price]

end NR15.Root.DNS.RangeCheck
