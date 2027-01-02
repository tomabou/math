import NR15.Root.Rebuild

/-! Repairing a path after an insertion or a permanent deletion.
The number of full row scans is bounded by the height. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.RangeCheck
open NR53 NR15.Run Finset
variable {F : Type} [Field F] [DecidableEq F]
  {A z : Grid F} {s : Shape} {l : Stack} {v t j d n : ℕ}

def repair (s : Shape) (A : Grid F) (l : Stack) (z : Grid F) (v : ℕ) : Grid F :=
  if v = 0 then z else repair s A l (rewrite s A z v l) (v/2)
termination_by v
decreasing_by omega

theorem Consistent.repair (p : Consistent s A z v l) :
    Consistent s A (RangeCheck.repair s A l z v) 0 l := by
  induction v using Nat.strong_induction_on generalizing z with
  | h v ih =>
    rw [RangeCheck.repair]
    split
    next h => exact h ▸ p
    exact ih _ (by omega : v/2 < v) p.advance

abbrev Path (F : Type) := (Shape × Grid F × Stack) × Grid F × ℕ
def testPath (x : Path F) := decide (x.2.2 ≠ 0)
def nextPath (x : Path F) : Path F :=
  (x.1,rewrite x.1.1 x.1.2.1 x.2.1 x.2.2 x.1.2.2,x.2.2/2)
def climb : Row (Path F) (Path F) :=
  fun x y t => testPath x = true ∧ 1 ≤ t ∧ (x.1.2.2.1:ℝ) ≤ t ∧ y = nextPath x

def Height : Row (Path F) (Grid F) := fun x y t => 1 ≤ t ∧
  Stopped climb testPath (x,x.2.2) (x.1,y,0) t

theorem paid_climb : Bill F (climb (F:=F)) := by
  apply Bill.uniform
  intro I a b T h
  have y : Budget T := fun i => (h i).2.1
  let g := fun x : Path F × ℕ => entry x.1.1.1 x.1.1.2.1 x.1.2.1 x.1.2.2 x.2
  have c := Stack.pay_spread (show Fixed F g by unfold g; circuit)
    (l:=fun x => x.1.2.2) (by circuit) (b:=fun _ _ => (0:F)) (by circuit)
    y (a:=a) (fun i => (h i).2.2.1)
  let f := fun x : Path F × Mem F =>
    (x.1.1,store x.1.2.1 x.1.2.2 x.2,x.1.2.2/2)
  exact ((Paid.input.pair c).thenFixed (show Fixed F f by unfold f; circuit) y).congr
    (fun i => (h i).2.2.2.symm)

theorem paid_height : Bill F (Height (F:=F)) := by
  apply Bill.uniform
  intro I a b T h
  have g := paid_climb.stop (test:=testPath (F:=F)) (by circuit) fun c => ⟨c.1,c.2.1⟩
  exact (((show Fixed F (fun x : Path F => (x,x.2.2)) by circuit).paid a
    (fun i => (h i).1)).seq
      (g.paid (b:=fun i => ((a i).1,b i,0)) fun i => (h i).2)).snd.fst

theorem height (s : Shape) (A z : Grid F) (l : Stack) (v : ℕ) (h : v < 2^d) :
    ∃ k ≤ v, ∃ b ≤ ((d*(l.1+1):ℕ):ℝ),
      Walk climb ((s,A,l),z,v) ((s,A,l),repair s A l z v,0) b k := by
  induction d generalizing v z with
  | zero =>
    have : v = 0 := by simp at h; omega
    subst v
    rw [repair,ite_eq_left rfl]
    exact ⟨0,le_rfl,0,by simp,.nil _⟩
  | succ d ih =>
    rw [repair]
    split
    next h =>
      subst v
      exact ⟨0,le_rfl,0,by simp; positivity,.nil _⟩
    rw [pow_succ] at h
    obtain ⟨k,a,b,c,y⟩ := ih (rewrite s A z v l) (v/2) (by omega)
    have p : climb ((s,A,l),z,v) (nextPath ((s,A,l),z,v)) (l.1+1) :=
      ⟨by simp [testPath]; omega,by simp,by simp,rfl⟩
    refine ⟨k+1,by omega,_,?_,.cons p y⟩
    push_cast at *
    nlinarith

def charge (n k : ℕ) := ((ticks n+1)*(k+1)+1:ℕ)

theorem work (s : Shape) (A z : Grid F) (l : Stack) (h : v < 2*n) :
    Height ((s,A,l),z,v) (repair s A l z v) (charge n l.1) := by
  obtain ⟨k,a,b,c,y⟩ := height s A z l v (d:=ticks n+1) (by
    rw [pow_succ]; have := (tick_bounds n).1; omega)
  refine ⟨by simp [charge]; positivity,k,b,y,a,by simp [testPath],?_⟩
  rw [charge,Nat.cast_add,Nat.cast_one]
  exact add_le_add c le_rfl

end NR15.Root.DNS.RangeCheck
