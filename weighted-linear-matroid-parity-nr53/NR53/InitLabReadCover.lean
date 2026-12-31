import NR53.DelayFlow
import NR53.DelayAudit

/-! Evaluate one read recipe with a specified ambient price per lookup. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.ReadRecipe
variable {F X Y Z R : Type} [Field F] [DecidableEq F] {q b : ℕ}

def charged (r : Mem R) (q : ℕ) : {A B : Type} → ReadRecipe F R A B → A → B × ℕ
  | _,_,.plain p,x => p.metered q x
  | _,_,.ref i,x => let y := i.metered q x; (r y.1,y.2+q)
  | _,_,.pair g h,x =>
    let a := g.charged r q x
    let b := h.charged r q x
    ((a.1,b.1),a.2+b.2)
  | _,_,.prepare p g,x =>
    let a := p.metered q x
    let b := g.charged r q a.1
    (b.1,a.2+b.2)
  | _,_,.branch t g h,x =>
    let a := t.metered q x
    let b := if a.1 then g.charged r q x else h.charged r q x
    (b.1,a.2+1+b.2)
  | _,_,.store g i h,x =>
    let a := g.charged r q x
    let j := i.metered q x
    let b := h.charged r q x
    (NR53.store a.1 j.1 b.1,a.2+j.2+b.2+1)
  | _,_,.array g,x => (fun i => (g.charged r q (x,i)).1,1)

/-! Changing the lookup price preserves every returned value and bounds the work by a scalar multiple. -/
theorem charged_correct (g : ReadRecipe F R X Y) (r : Mem R) (x : X) (h : 1 ≤ q) :
    (g.charged r q x).1 = (g.run r x).1 ∧ (g.charged r q x).2 ≤ (g.run r x).2*q := by
  induction g with
  | plain p => exact Scope.cost_bound p x h
  | ref i =>
    simp only [charged,run,(Scope.cost_bound i x h).1,Nat.add_mul,Nat.one_mul,true_and]
    exact Nat.add_le_add_right (Scope.cost_bound i x h).2 _
  | pair _ _ j k =>
    simp only [charged,run,Nat.add_mul]
    exact ⟨congrArg₂ Prod.mk (j _).1 (k _).1,Nat.add_le_add (j _).2 (k _).2⟩
  | prepare p u j =>
    simp only [charged,run,(Scope.cost_bound p x h).1,Nat.add_mul]
    exact ⟨(j _).1,Nat.add_le_add (Scope.cost_bound p x h).2 (j _).2⟩
  | branch p _ _ j k =>
    simp only [charged,run,(Scope.cost_bound p x h).1,Nat.add_mul,Nat.one_mul]
    split
    · exact ⟨(j _).1,Nat.add_le_add (Nat.add_le_add (Scope.cost_bound p x h).2 h) (j _).2⟩
    exact ⟨(k _).1,Nat.add_le_add (Nat.add_le_add (Scope.cost_bound p x h).2 h) (k _).2⟩
  | store _ i _ j k =>
    simp only [charged,run,Nat.add_mul,Nat.one_mul,(Scope.cost_bound i x h).1,(j _).1,(k _).1,true_and]
    exact Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (j _).2 (Scope.cost_bound i x h).2) (k _).2) h
  | array g j =>
    simp only [charged,run,Nat.one_mul]
    exact ⟨funext (fun i => (j (x,i)).1),h⟩

/-! A successful reserve check bounds each suspended lookup, including every nested table and every index. -/
def Budgeted (r : Mem R) (q c : ℕ) : {A B : Type} → ReadRecipe F R A B → A → Prop
  | _,_,.plain _,_ | _,_,.ref _,_ => True
  | _,_,.pair g h,x | _,_,.store g _ h,x =>
      g.Budgeted r q c x ∧ h.Budgeted r q c x
  | _,_,.prepare p g,x => g.Budgeted r q c (p.metered q x).1
  | _,_,.branch p g h,x => if (p.metered q x).1 then g.Budgeted r q c x else h.Budgeted r q c x
  | _,_,.array g,x => ∀ i, (g.charged r q (x,i)).2 ≤ c ∧ g.Budgeted r q c (x,i)

theorem Safe.budgeted {g : ReadRecipe F R X Y} {r : Mem R} {x : X}
    (w : g.Safe r b x) (h : 1 ≤ q) : g.Budgeted r q (b*q) x := by
  induction g with
  | plain | ref => trivial
  | pair _ _ j k | store _ _ _ j k => exact ⟨j w.1,k w.2⟩
  | prepare p _ j =>
    rw [Budgeted,(Scope.cost_bound p x h).1]
    exact j w
  | branch p _ _ j k =>
    rw [Budgeted,(Scope.cost_bound p x h).1]
    rw [Safe] at w
    split
    next e => rw [ite_eq_left e] at w; exact j w
    next e => rw [ite_eq_right e] at w; exact k w
  | array v j =>
    intro i
    exact ⟨(v.charged_correct _ _ h).2.trans (Nat.mul_le_mul_right q (w i).1),j (w i).2⟩

theorem Fits.budgeted {g : ReadRecipe F R X Y} {r : Mem R} {x : X}
    (w : g.Fits r b x) (h : 1 ≤ q) :
    (g.charged r q x).2 ≤ b*q ∧ g.Budgeted r q (b*q) x :=
  ⟨(g.charged_correct _ _ h).2.trans (Nat.mul_le_mul_right _ w.1),w.2.budgeted h⟩

/-! Separate the lookup itself from the work of the suspended recipe. -/
/-- One ordinary read leaves enough of the slot to pay the complete recipe.
Each future read from a nested suspended table has the same guarantee. -/
def Covered (g : ReadRecipe F R X Y) (r : Mem R) (q slot : ℕ) (x : X) (y : Y) :=
  let t := g.charged r q x
  t.1 = y ∧ q+t.2 ≤ slot ∧ g.Budgeted r q (slot-q) x

theorem Fits.covered {g : ReadRecipe F R X Y} {r : Mem R} {x : X}
    (w : g.Fits r b x) (h : 1 ≤ q) :
    g.Covered r q (q+b*q) x (g.run r x).1 := by
  obtain ⟨a,z⟩ := w.budgeted h
  refine ⟨(g.charged_correct _ _ h).1,Nat.add_le_add_left a _,?_⟩
  rwa [Nat.add_sub_cancel_left]

end NR53.ReadRecipe
