import NR53.ArchiveCost
import NR53.Amortized
import NR53.ArchiveAssemble
import NR53.ArchiveLocate

/-! Copying the live prefix of a file into a shared scalar array, with an explicit offset and length. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Archive
open Finset
variable {F X Y : Type} [Field F] {I : Type*} {T : I → ℝ}
variable {i j k l m n t u b r σ : ℕ}
variable [DecidableEq F]

section
variable {q : File X} {X₀ : Type} {a : X}

section

abbrev Region := ℕ × ℕ
def before (x y : File X) := x.1 ≤ y.1 ∧ ∀ i < x.1, y.2 i = x.2 i
def Inside (c : Region) (q : File X) := c.1 + c.2 ≤ q.1
def Sees (c : Region) (q p : File X) :=
  Inside c q ∧ c.2 = p.1 ∧ ∀ i < p.1, q.2 (c.1 + i) = p.2 i

def copyInto (q : File X) (p : Mem X) (n : ℕ) := scan q (fun i a => snoc a (p i)) n

variable {y r : File X} {c : Region}
theorem before.refl (q : File X) : before q q := ⟨le_rfl,fun _ _ => rfl⟩

theorem before.trans (a : before q y) (b : before y r) : before q r :=
  ⟨a.1.trans b.1,fun i h => (b.2 i (h.trans_le a.1)).trans (a.2 i h)⟩

theorem Sees.weaken (a : Sees c q y) (b : before q r) : Sees c r y := by
  refine ⟨a.1.trans b.1,a.2.1,fun i h => (b.2 _ ?_).trans (a.2.2 i h)⟩
  exact (Nat.add_lt_add_left (h.trans_eq a.2.1.symm) c.1).trans_le a.1

theorem copied (q : File X) (p : Mem X) (n : ℕ) :
    (copyInto q p n).1 = q.1+n ∧ before q (copyInto q p n) ∧
    Sees (q.1,n) (copyInto q p n) (n,p) := by
  induction n with
  | zero =>
    exact ⟨rfl,before.refl _,le_rfl,rfl,fun i h => (Nat.not_lt_zero i h).elim⟩
  | succ n ih =>
    change (snoc (copyInto q p n) (p n)).1 = _ ∧ before q (snoc (copyInto q p n) (p n)) ∧
      Sees _ (snoc (copyInto q p n) (p n)) _
    have d : before (copyInto q p n) (snoc (copyInto q p n) (p n)) :=
      ⟨Nat.le_succ _,fun i h => snoc_prior _ h⟩
    have l : (snoc (copyInto q p n) (p n)).1 = q.1+(n+1) := by rw [snoc];simp [ih.1,Nat.add_assoc]
    refine ⟨l,ih.2.1.trans d,l.ge,rfl,?_⟩
    intro i h
    change i < n+1 at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with r|r
    · exact (ih.2.2.weaken d).2.2 _ r
    subst i
    change (snoc _ _).2 (q.1+n) = _
    rw [← ih.1,snoc_get]

end

/-! Transfer each record once, retaining the address of every row and all earlier addresses. -/
abbrev Group (X : Type) := File X × Mem Region

def extend (a : Group X) (p : File X) (i : ℕ) : Group X :=
  (copyInto a.1 p.2 p.1,store a.2 i (a.1.1,p.1))

def joinRows (q : File X) (p : Mem (File X)) (n : ℕ) :=
  scan (q,fun _ => (0,0)) (fun i a => extend a (p i) i) n

def volume (n : ℕ) (p : Mem (File X)) := ∑ i ∈ range n, (p i).1

theorem joined (q : File X) (p : Mem (File X)) (n : ℕ) :
    (joinRows q p n).1.1 = q.1 + volume n p ∧ before q (joinRows q p n).1 ∧
    ∀ i < n, Sees ((joinRows q p n).2 i) (joinRows q p n).1 (p i) := by
  induction n with
  | zero =>
    refine ⟨?_,before.refl _,fun i h => (Nat.not_lt_zero i h).elim⟩
    simp [joinRows,scan,volume]
  | succ n ih =>
    have w := copied (joinRows q p n).1 (p n).2 (p n).1
    rw [show joinRows q p (n+1) = extend (joinRows q p n) (p n) n from rfl]
    refine ⟨?_,ih.2.1.trans w.2.1,?_⟩
    · rw [show volume (n+1) p = volume n p + (p n).1 from sum_range_succ _ _]
      exact w.1.trans (by rw [ih.1,Nat.add_assoc])
    intro i l
    rcases Nat.lt_succ_iff_lt_or_eq.mp l with r|r
    · simp only [extend,store,ite_eq_right r.ne]
      exact (ih.2.2 i r).weaken w.2.1
    subst i
    simp only [extend,store,ite_true]
    exact w.2.2

/-! The charge for joining rows depends on the total number of live cells plus the number of row delimiters. -/
abbrev Task (X : Type) := File X × Mem (File X) × ℕ

theorem pay_copy (x : I → File X × File X) (h : Budget T) (r : ∀ i, ((x i).2.1:ℝ) ≤ T i) :
    Paid F x (fun i => copyInto (x i).1 (x i).2.2 (x i).2.1) T := by
  have v := Fixed.var (F:=F) (X:=((File X × File X) × ℕ) × File X)
  exact Fixed.right.fst.payScan Fixed.left
    (fixed_snoc v.snd (v.fst.fst.snd.snd.get v.fst.snd)) x h r

theorem pay_join (x : I → Task X) (h : Budget T)
    (r : ∀ i, (volume (x i).2.2 (x i).2.1:ℝ)+(x i).2.2 ≤ T i) :
    Paid F x (fun i => joinRows (x i).1 (x i).2.1 (x i).2.2) T := by
  let f := fun i => (x i).2.2
  let w := fun i => joinRows (x i).1 (x i).2.1
  let u := fun i j => (((x i).2.1 j).1:ℝ)+1
  have y := Fixed.var (F:=F) (X:=Task X)
  have e : ∀ i j, 1 ≤ u i j := fun i j => le_add_of_nonneg_left (Nat.cast_nonneg _)
  refine Paid.amortized (n:=f) (s:=w) (U:=u) h (fun i j _ => e i j) 1 ?_
    Paid.input.snd.snd ((y.fst.pair ((Fixed.num 0).pair (.num 0)).empty).paid x h) ?_
  · intro i
    simpa only [f,u,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,
      Nat.cast_one,one_mul,volume,Nat.cast_sum] using r i
  let t := fun j : Tick f => ((x j.1,j.2.val),w j.1 j.2.val)
  have b : Budget (fun j : Tick f => u j.1 j.2.val) := fun j => e _ _
  have v := Fixed.var (F:=F) (X:=(Task X × ℕ) × Group X)
  have p := v.fst.fst.snd.fst.get v.fst.snd
  have a := (v.snd.fst.pair p).paid t b
  exact (a.seq (pay_copy _ b (fun j => le_add_of_nonneg_right zero_le_one))).pair
    ((v.snd.snd.put v.fst.snd (v.snd.fst.fst.pair p.fst)).paid t b)

end

/-! A read from a concatenated row uses only an address translation. No subarray is created by the algorithm. -/
section
variable {q : Times} {d : Deltas F} {c e : Region}
  {q₀ : Times} {d₀ : Deltas F} {z : Mem (Data F)} {g : Pile F}

def offset (c : Region) (q : File X) : File X := (c.2,fun i => q.2 (c.1+i))

theorem offset_rank (h : Sees c d₀ d) (w : Ordered d n) (k : ℕ) :
    rank (offset c d₀) k = rank d k := by
  have r := w.split k
  apply Split.exact
  have e : (offset c d₀).1 = d.1 := h.2.1
  refine ⟨r.bound.trans_eq e.symm,?_,?_⟩
  · intro i a
    rw [past,offset]
    dsimp only
    rw [h.2.2 _ (a.trans_le r.bound)]
    exact r.before i a
  intro i a b
  rw [past,offset]
  dsimp only
  rw [h.2.2 _ (b.trans_eq e)]
  exact r.after i a (b.trans_eq e)

theorem offset_pair (h : Sees c d₀ d) (w : Ordered d n) (k : ℕ) :
    pairAt (offset c d₀) k = pairAt d k := by
  rw [pairAt,offset_rank h w,pairAt]
  by_cases b : rank d k = 0
  · simp [decode,b]
  have l := (w.split k).bound
  simp only [decode,offset,h.2.2 _ (show rank d k - 1 < d.1 by omega)]

theorem offset_record (a : Sees c q₀ q) (h : Sees e d₀ d) (w : Ordered d q.1) (v : k < q.1)
    (b : Foot F) (i j : ℕ) :
    record b i j (offset c q₀) (offset e d₀) k = record b i j q d k := by
  have u : k-1 < q.1 := by omega
  have r : 0 < q.1 := by omega
  simp only [record,offset_pair h w]
  simp only [saved,added,atTime,offset,a.2.2 k v,a.2.2 _ u,a.2.2 0 r]

/-! An address refers to one clock row and one coefficient row. Reallocation preserves the whole scalar record, including its frozen snapshot index. -/
section

abbrev Rows (F : Type) := Times × Deltas F
abbrev Entry (F : Type) := Foot F × ℕ × Region × Region
abbrev Path (F : Type) := Segments (Entry F)

def select (a : Rows F) (i : ℕ) (v : Entry F) (k : ℕ) :=
  record v.1 i v.2.1 (offset v.2.2.1 a.1) (offset v.2.2.2 a.2) k

def Later (a b : Rows F) := before a.1 b.1 ∧ before a.2 b.2
def Valid (a : Rows F) (σ : ℕ) (v : Entry F) (k : ℕ) :=
  ∃ (q : Times) (d : Deltas F), Sees v.2.2.1 a.1 q ∧ Sees v.2.2.2 a.2 d ∧
    Ordered d q.1 ∧ k < q.1 ∧ (q.2 k).2 < σ

variable {v : Entry F} {a a' : Rows F}

theorem Valid.stable (r : Valid a σ v k) (w : Later a a') (i : ℕ) :
    select a' i v k = select a i v k := by
  obtain ⟨q,d,p,h,u,b,_⟩ := r
  rw [select,select,offset_record p h u b,offset_record (p.weaken w.1) (h.weaken w.2) u b]

theorem Valid.bound (r : Valid a σ v k) (i : ℕ) :
    (select a i v k).2.2.2.1 < σ ∧ v.2.2.2.2 ≤ a.2.1 := by
  obtain ⟨q,d,p,h,u,b,e⟩ := r
  rw [select,offset_record p h u b]
  exact ⟨e,(Nat.le_add_left _ _).trans h.1⟩

end

end

end NR53.Front.Archive
