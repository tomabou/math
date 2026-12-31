import NR53.SealKeys
import NR53.SpliceProbeEntry

/-! Each nonzero secondary use may retire its source and reposition its target. Keep the earliest time and its permanent handle together. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Cue
open Front OrderTree Splice Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ} {d : Ids}

abbrev Item := (Bool × ℕ) × (Bool × ℕ) × Bool × ℕ × ℕ
abbrev Pool := Ids × Ids × Mem ℕ × Mem ℕ
def empty (n : ℕ) : Pool :=
  ((0,fun _ => 0),(0,fun _ => 0),(fun _ => n+2),fun _ => 0)
def emit (x : Bool × ℕ) (d : Ids) := if x.1 then pushId x.2 d else d
def give (x : Item) := x.2.1
def pull (x : Item) := ((give x).1 && x.2.2.1,(give x).2)
def point (x : Item) := x.2.2.2
def add (x : Item) (b : Pool) : Pool :=
  let y := give x
  let z := point x
  let a := if y.1 && decide (z.1 < b.2.2.1 y.2) then
      (store b.2.2.1 y.2 z.1,store b.2.2.2 y.2 z.2)
    else b.2.2
  (emit (pull x) (emit x.1 b.1),emit y b.2.1,a)

def fold (n : ℕ) (d : Ids) (v : Mem Item) :=
  scan (empty n) (fun k b => add (v (d.2 k)) b)

def Grants (x : Item) (i : ℕ) := (give x).1 = true ∧ (give x).2 = i
def Retires (x : Item) (i : ℕ) :=
  (x.1.1 = true ∧ x.1.2 = i) ∨ (Grants x i ∧ x.2.2.1 = true)

theorem occurs_iff : occurs d i ↔ i ∈ Log.Renew.ids d := by
  simp [occurs,Log.Renew.ids]

theorem emitted (x : Bool × ℕ) :
    occurs (emit x d) i ↔ occurs d i ∨ (x.1 = true ∧ x.2 = i) := by
  unfold emit
  split <;> simp_all only [occurs_push,Bool.false_eq_true,true_and,false_and,or_false]

theorem emit_size (x : Bool × ℕ) (d : Ids) : (emit x d).1 ≤ d.1+1 := by
  unfold emit; split
  · exact le_rfl
  exact Nat.le_succ _

/-! Sparse lists describe exactly the sets to remove and insert. Repeated inputs cost time but do not change the sets. -/
section
variable {v : Mem Item}

theorem listings (v : Mem Item) (n : ℕ) (d : Ids) (l : ℕ) :
    let b := fold n d v l
    (∀ i, occurs b.1 i ↔ ∃ j < l, Retires (v (d.2 j)) i) ∧
    (∀ i, occurs b.2.1 i ↔ ∃ j < l, Grants (v (d.2 j)) i) ∧
    b.1.1 ≤ 2*l ∧ b.2.1.1 ≤ l := by
  induction l with
  | zero => simp [fold,scan,empty,occurs]
  | succ l ih =>
    let b := fold n d v l
    let x := v (d.2 l)
    change (∀ i, occurs (add x b).1 i ↔ _) ∧ (∀ i, occurs (add x b).2.1 i ↔ _) ∧
      (add x b).1.1 ≤ _ ∧ (add x b).2.1.1 ≤ _
    obtain ⟨e,g,z,y⟩ := ih
    refine ⟨fun i => ?_,fun i => ?_,?_,?_⟩
    · simp only [add,emitted,b,e,pull,Grants,Retires,Nat.exists_lt_succ_right,
        Bool.and_eq_true,x]
      rw [or_assoc]
      exact or_congr Iff.rfl (or_congr Iff.rfl (by rw [and_right_comm]))
    · simp only [add,emitted,b,g,Grants,Nat.exists_lt_succ_right,x]
    · exact (emit_size (pull x) (emit x.1 b.1)).trans ((Nat.succ_le_succ
        (emit_size x.1 b.1)).trans (by unfold b;omega))
    exact (emit_size (give x) b.2.1).trans (Nat.succ_le_succ y)

theorem outputs (v : Mem Item) (n : ℕ) (d : Ids) :
    let b := fold n d v d.1
    (∀ i, i ∈ Log.Renew.ids b.1 ↔ ∃ k, occurs d k ∧ Retires (v k) i) ∧
    (∀ i, i ∈ Log.Renew.ids b.2.1 ↔ ∃ k, occurs d k ∧ Grants (v k) i) ∧
    b.1.1 ≤ 2*d.1 ∧ b.2.1.1 ≤ d.1 := by
  have a (f : ℕ → Prop) : (∃ j < d.1, f (d.2 j)) ↔ ∃ k, occurs d k ∧ f k := by
    exact ⟨fun ⟨j,l,h⟩ => ⟨_,⟨j,l,rfl⟩,h⟩,fun ⟨_,⟨j,l,rfl⟩,h⟩ => ⟨_,l,h⟩⟩
  obtain ⟨e,g,b⟩ := listings v n d d.1
  exact ⟨fun i => occurs_iff.symm.trans ((e i).trans (a (fun j => Retires (v j) i))),
    fun i => occurs_iff.symm.trans ((g i).trans (a (fun j => Grants (v j) i))),b⟩

end

/-! Only two scalar memories are changed at a target. Both identify a single earliest winning record. -/
section

def choice (b : Pool) (i : ℕ) := (b.2.2.1 i,b.2.2.2 i)
def better (x : Item) (i : ℕ) (b : Pool) :=
  Grants x i ∧ (point x).1 < (choice b i).1

theorem choice_win {x : Item} {b : Pool} (h : better x i b) :
    choice (add x b) i = point x := by
  obtain ⟨⟨a,rfl⟩,g⟩ := h
  simp [choice] at g
  simp [choice,add,a,g,store_same]

theorem choice_keep {x : Item} {b : Pool} (h : ¬better x i b) :
    choice (add x b) i = choice b i := by
  simp only [choice,add,Bool.and_eq_true,decide_eq_true_eq]
  split
  next e =>
    have u : i ≠ (give x).2 := fun r => h ⟨⟨e.1,r.symm⟩,by rw [r];exact e.2⟩
    simp only [store_other _ _ u]
  rfl

variable {v : Mem Item}
theorem breaks (n : ℕ) (d : Ids) (v : Mem Item) (l i : ℕ) :
    let a := choice (fold n d v l) i
    (a = (n+2,0) ∨ ∃ j < l, Grants (v (d.2 j)) i ∧ a = point (v (d.2 j))) ∧
    ∀ j < l, Grants (v (d.2 j)) i → a.1 ≤ (point (v (d.2 j))).1 := by
  induction l with
  | zero => exact ⟨.inl rfl,fun _ l => (Nat.not_lt_zero _ l).elim⟩
  | succ l ih =>
    let x := v (d.2 l)
    let b := fold n d v l
    rw [show fold n d v (l+1) = add x b from rfl]
    by_cases h : better x i b
    · rw [choice_win h]
      refine ⟨.inr ⟨_,Nat.lt_succ_self l,h.1,rfl⟩,fun j e q => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ e) with rfl|g
      · exact le_rfl
      exact h.2.le.trans (ih.2 _ g q)
    rw [choice_keep h]
    constructor
    · exact ih.1.imp_right fun ⟨j,e,a⟩ => ⟨_,Nat.lt_succ_of_lt e,a⟩
    intro j e q
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ e) with rfl|g
    · exact le_of_not_gt fun t => h ⟨q,t⟩
    exact ih.2 j g q

theorem best {l i : ℕ} (m : occurs d l) (g : Grants (v l) i)
    (p : (point (v l)).1 < n+2) :
    let a := choice (fold n d v d.1) i
    (∃ j, occurs d j ∧ Grants (v j) i ∧ a = point (v j)) ∧
    ∀ k, occurs d k → Grants (v k) i → a.1 ≤ (point (v k)).1 := by
  obtain ⟨e,h⟩ := breaks n d v d.1 i
  obtain ⟨j,q,rfl⟩ := m
  have z := (h j q g).trans_lt p
  have r := e.resolve_left (fun a => by rw [a] at z;exact z.false)
  obtain ⟨j,v,q⟩ := r
  refine ⟨⟨_,⟨j,v,rfl⟩,q⟩,?_⟩
  rintro _ ⟨k,u,rfl⟩ a
  exact h k u a

end

end NR53.Reserve.Cue
