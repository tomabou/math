import NR53.PendingAction

/-! W.6 timestamps. Time zero and the first s positive times share one interval. Per-time congestion implies an interval bound even with zero-time operations and arbitrary skipped intervals. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Windows.Pending
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j l s w c : ℕ} {δ : ℝ} {u v : Mem Bool} {x y : Mem F}

section

def epoch (s t : ℕ) := (t-1)/s
def stamp (s : ℕ) (a : Action F) := epoch s (clock a)
def records (A : Mem (Action F)) (l s k : ℕ) (b o : Bool) :=
  (range l).filter (fun i => stamp s (A i) = k ∧ bulk (A i) = true ∧
    side (A i) = b ∧ mode (A i) = o)

def marked (A : Mem (Action F)) (l s k : ℕ) (b o : Bool) (r : ℕ) :=
  (records A l s k b o).filter (fun i => mask (A i) r)

def stamps (A : Mem (Action F)) (l : ℕ) (b o : Bool) (r t : ℕ) :=
  (range l).filter (fun i => clock (A i) = t ∧ bulk (A i) = true ∧
    side (A i) = b ∧ mode (A i) = o ∧ mask (A i) r = true)

def related (n : ℕ) (u v : Mem Bool) :=
  group n u ⊆ group n v ∨ group n v ⊆ group n u ∨ Disjoint (group n u) (group n v)

structure Schedule (n p s c : ℕ) (A : Mem (Action F)) (l : ℕ) : Prop extends Room n p s where
  legal : ∀ i < l, Legal n p (A i)
  rising : ∀ i < l, ∀ j < l, i ≤ j → clock (A i) ≤ clock (A j)
  depth : ∀ b o r, r < span n p b → ∀ t, #(stamps A l b o r t) ≤ c
  width : ∀ k b o, #(records A l s k b o) ≤ span p n b
  family : ∀ k b o, ∀ i ∈ records A l s k b o, ∀ j ∈ records A l s k b o,
    related (span n p b) (mask (A i)) (mask (A j))

variable {A : Mem (Action F)} {b o : Bool} {r t : ℕ}

theorem mem_records :
    i ∈ records A l s k b o ↔ i < l ∧ stamp s (A i) = k ∧
      bulk (A i) = true ∧ side (A i) = b ∧ mode (A i) = o := by
  simp [records]

theorem clock_band (q : 0 < s) (e : epoch s t = k) : t ∈ Icc (k*s) (k*s+s) := by
  subst k
  have a := Nat.div_mul_le_self (t-1) s
  have v := Nat.lt_mul_div_succ (t-1) q
  rw [mul_add,mul_one,mul_comm s] at v
  rw [mem_Icc,epoch];omega

theorem Schedule.interval (h : Schedule n p s c A l) (k : ℕ) (b o : Bool)
    (e : r < span n p b) : #(marked A l s k b o r) ≤ (2*c)*s := by
  have v : Set.MapsTo (fun i => clock (A i)) (marked A l s k b o r : Set ℕ)
      (Icc (k*s) (k*s+s) : Finset ℕ) := by
    intro i u
    exact clock_band h.pos (mem_records.mp (mem_filter.mp u).1).2.1
  rw [card_eq_sum_card_fiberwise v]
  calc
    _ ≤ ∑ _ ∈ Icc (k*s) (k*s+s), c := by
      apply sum_le_sum
      intro t _
      refine le_trans (card_le_card ?_) (h.depth b o r e t)
      intro i g
      obtain ⟨u,y⟩ := mem_filter.mp g
      obtain ⟨d,f⟩ := mem_filter.mp u
      obtain ⟨a,_,x,z,v⟩ := mem_records.mp d
      exact mem_filter.mpr ⟨mem_range.mpr a,y,x,z,v,f⟩
    _ = (s+1)*c := by rw [sum_const,Nat.card_Icc,smul_eq_mul];congr 1;omega
    _ ≤ (2*c)*s := by
      rw [show 2*c*s=2*s*c by ring]
      exact Nat.mul_le_mul_right _ (by have := h.pos;omega)

end

/-! Every actual pending mask came from a different bulk request earlier in this interval. Identical masks from distinct requests remain distinct. -/
section
variable {A : Mem (Action F)} {b o : Bool} {r t : ℕ} {d : Piece F} {z : Board F}

def Origin (A : Mem (Action F)) (l s k : ℕ) (b o : Bool) (d : Piece F) :=
  ∃ f : Mem ℕ, (∀ i < d.1, f i ∈ records A l s k b o ∧ d.2.1 i = mask (A (f i))) ∧
    ∀ i < d.1, ∀ j < d.1, f i = f j → i = j

def Traced (A : Mem (Action F)) (l s k : ℕ) (z : Board F) :=
  ∀ b o, Origin A l s k b o (slot z b o)

theorem traced_start (B : Grid F) : Traced A l s k (start B) := by
  intro b o
  have a : (slot (start B) b o).1 = 0 := by cases b <;> cases o <;> rfl
  exact ⟨id,by simp [a],by simp [a]⟩

theorem records_mono (e : l ≤ m) : records A l s k b o ⊆ records A m s k b o := by
  intro i u
  obtain ⟨g,h⟩ := mem_records.mp u
  exact mem_records.mpr ⟨g.trans_le e,h⟩

theorem Origin.later (h : Origin A l s k b o d) (e : l ≤ m) :
    Origin A m s k b o d := by
  obtain ⟨f,u,v⟩ := h
  exact ⟨f,fun i a => ⟨records_mono e (u i a).1,(u i a).2⟩,v⟩

theorem Origin.add (h : Origin A l s k b o d)
    (e : l ∈ records A (l+1) s k b o) :
    Origin A (l+1) s k b o (grow n d (mask (A l)) x y) := by
  obtain ⟨f,u,v⟩ := h
  have a (i : ℕ) (r : i < d.1) := (mem_records.mp (u i r).1).1
  refine ⟨store f d.1 l,?_,?_⟩
  · intro i r
    change i < d.1+1 at r
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ r) with g|g
    · simpa [grow,g] using e
    · simp only [grow,store_other _ _ g.ne]
      exact ⟨records_mono (Nat.le_succ l) (u i g).1,(u i g).2⟩
  · intro i r j t z
    change i < d.1+1 at r
    change j < d.1+1 at t
    unfold store at z
    split_ifs at z
    · omega
    · have := a j (by omega);omega
    · have := a i (by omega);omega
    · exact v i (by omega) j (by omega) z

/-! The log invariant is preserved by the executed command. Scalar writes leave its witness unchanged. Bulk updates extend only one witness. -/
theorem slot_push {a f : Bool} :
    slot (push n p z a f r u x) b o =
      if a = b ∧ f = o then
        grow (span n p a) (slot z b o) u x (snapshot n p z a r)
      else slot z b o := by
  cases a <;> cases f <;> cases b <;> cases o <;> rfl

theorem Traced.later (h : Traced A l s k z) (q : l ≤ m) :
    Traced A m s k z := fun b o => (h b o).later q

/-! The only shape assumptions are on the direct request sequence. They imply the hypotheses for all four matrix products and for every online access, at every prefix. -/
theorem Origin.width (h : Origin A l s k b o d) :
    d.1 ≤ #(records A l s k b o) := by
  obtain ⟨f,u,v⟩ := h
  rw [← card_range d.1]
  exact card_le_card_of_injOn f (fun _ e => (u _ (mem_range.mp e)).1)
    (fun i a j t => v _ (mem_range.mp a) _ (mem_range.mp t))

theorem Origin.family (h : Origin A l s k b o d) (e : Schedule n p s c A l) :
    NestedRows (span n p b) d.1 d.2.1 := by
  obtain ⟨f,u,v⟩ := h
  intro i a j t
  rw [(u _ a).2,(u _ t).2]
  exact e.family k b o _ (u i a).1 _ (u j t).1

theorem Origin.light (h : Origin A l s k b o d) (e : Schedule n p s c A l) :
    Sparse (span n p b) d.1 (2*c*s) d.2.1 := by
  obtain ⟨f,u,v⟩ := h
  intro j t
  refine le_trans (card_le_card_of_injOn f ?_ ?_) (e.interval k b o t)
  · intro i r
    obtain ⟨a,q⟩ := mem_group.mp r
    exact mem_filter.mpr ⟨(u i a).1,by rw [← (u i a).2];exact q⟩
  · exact fun i a j g => v _ (mem_group.mp a).1 _ (mem_group.mp g).1

theorem Schedule.ready (e : Schedule n p s c A l) (h : Traced A l s k z)
    (v : Valid n p z) : Ready n p s (2*c) z := by
  refine ⟨e.toRoom,⟨?_,?_,fun b o => (h b o).width.trans (e.width k b o)⟩,v⟩
  · exact ⟨⟨(h true true).light e,(h true false).light e⟩,
      ⟨(h false true).light e,(h false false).light e⟩⟩
  · exact ⟨⟨(h true true).family e,(h true false).family e⟩,
      ⟨(h false true).family e,(h false false).family e⟩⟩

end

/-! Change of interval is detected by one quotient and a comparison with the last interval. At most one table is materialized, regardless of jump length. -/
section
variable {A : Mem (Action F)} {b o : Bool} {r t : ℕ} {d : Piece F} {z : Board F}
variable {a : Action F} {B : Grid F}

def same (s k : ℕ) (a : Action F) := decide (k = stamp s a)
def before (n p s k : ℕ) (z : Board F) (a : Action F) :=
  if same s k a then z else flush n p s z

def process (n p s k : ℕ) (z : Board F) (a : Action F) :=
  execute n p (before n p s k z a) a

def last (s : ℕ) (A : Mem (Action F)) : ℕ → ℕ
  | 0 => 0
  | j+1 => stamp s (A j)

def buffer (n p s : ℕ) (A : Mem (Action F)) (B : Grid F) :=
  scan (start B) (fun j z => (process n p s (last s A j) z (A j)).2)

theorem Ready.before_step (q : Ready n p s c z) :
    Ready n p s c (before n p s k z a) := by
  unfold before
  split
  · exact q
  · exact q.toRoom.initial _

theorem Represents.before_step (v : Represents n p z B) (q : Ready n p s c z) :
    Represents n p (before n p s k z a) B := by
  unfold before;split
  · exact v
  · exact v.flush_step q

theorem Traced.before_step (v : Traced A l s k z) :
    Traced A l s (stamp s a) (before n p s k z a) := by
  unfold before;split
  · rename_i e
    have p' : k = stamp s a := of_decide_eq_true e
    rw [← p'];exact v
  · exact traced_start _

/-! A direct specification and its representation agree at every prefix, including the prefix immediately preceding a timestamp change. -/

theorem Schedule.next (q : Schedule n p s c A l) (e : j < l) :
    last s A j ≤ stamp s (A j) := by
  cases j with
  | zero => exact Nat.zero_le _
  | succ j =>
    exact Nat.div_le_div_right (Nat.sub_le_sub_right
      (q.rising _ (by omega : j < l) _ e (Nat.le_succ j)) 1)

end

end NR53.Windows.Pending
