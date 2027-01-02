import NR53.ScanIds

/-! Cut a run at the next strictly later entry of a flipped axis. A single scan finds the earliest entry. The stop is exclusive. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Postorder.Split
open Finset
variable {F : Type} [Field F] [DecidableEq F] {n o j t k l m : ℕ}

section

abbrev Plan := (ℕ × ℕ) × Mem Bool × Mem (ℕ × Mem ℕ)
abbrev Cursor := ℕ × ℕ

abbrev pages (w : Plan) := w.1.1
abbrev width (w : Plan) := w.1.2
abbrev active (w : Plan) := w.2.1
abbrev stop (w : Plan) (p : ℕ) := (w.2.2 p).1
abbrev enter (w : Plan) (p : ℕ) := (w.2.2 p).2

def start (w : Plan) (p : ℕ) := if p = 0 then 0 else stop w (p-1)

def eligible (w : Plan) (a : Cursor) (i : ℕ) :=
  active w i && decide (a.2 < enter w a.1 i)

def step (w : Plan) (a : Cursor) (i b : ℕ) :=
  if eligible w a i && decide (enter w a.1 i < b) then enter w a.1 i else b

def boundary (w : Plan) (a : Cursor) :=
  scan (stop w a.1) (step w a) (width w)

def next (w : Plan) (a : Cursor) : Cursor :=
  if a.1 < pages w then
    (if boundary w a = stop w a.1 then a.1+1 else a.1, boundary w a)
  else a

def pos (w : Plan) : ℕ → Cursor :=
  scan (0,0) (fun _ => next w)

def live (w : Plan) := (range (width w)).filter (fun i => active w i)

def fuel (w : Plan) := pages w + (enumerate (active w) (width w)).1

def Valid (w : Plan) (a : Cursor) : Prop :=
  a.1 ≤ pages w ∧ start w a.1 ≤ a.2 ∧
    (if a.1 < pages w then a.2 < stop w a.1 else a.2 = start w a.1)

variable {w : Plan} {a b : Cursor} {i u : ℕ}
structure MinEntry (w : Plan) (a : Cursor) (t b : ℕ) : Prop where
  limit : b ≤ stop w a.1
  lower : ∀ i < t, eligible w a i = true → b ≤ enter w a.1 i
  hit : b = stop w a.1 ∨ ∃ i < t, eligible w a i = true ∧ b = enter w a.1 i

theorem earliest (w : Plan) (a : Cursor) :
    MinEntry w a (width w) (boundary w a) := by
  suffices h : ∀ t, MinEntry w a t (scan (stop w a.1) (step w a) t) from h _
  intro t
  induction t with
  | zero => exact ⟨le_rfl,by simp,.inl rfl⟩
  | succ t ih =>
    set b := scan (stop w a.1) (step w a) t
    change MinEntry w a (t+1) (step w a t b)
    simp only [step,Bool.and_eq_true,decide_eq_true_eq]
    split
    next e =>
      refine ⟨e.2.le.trans ih.limit,?_,.inr ⟨t,by omega,e.1,rfl⟩⟩
      intro i u h
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ u) with rfl|v
      · exact le_rfl
      exact e.2.le.trans (ih.lower i v h)
    next e =>
      refine ⟨ih.limit,?_,?_⟩
      · intro i u h
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ u) with rfl|v
        · exact le_of_not_gt (fun j => e ⟨h,j⟩)
        exact ih.lower _ v h
      rcases ih.hit with v|⟨i,l,u,r⟩
      · exact .inl v
      exact .inr ⟨i,by omega,u,r⟩

theorem fuel_eq (w : Plan) : fuel w = pages w + (live w).card := by
  unfold fuel live
  congr 1
  generalize width w = m
  induction m with
  | zero => simp [enumerate,scan]
  | succ m ih =>
    change (if active w m then pushId m (enumerate (active w) m)
      else enumerate (active w) m).1 = _
    rw [range_add_one,filter_insert]
    split <;> simp [pushId, *]

end

/-! The cursor stays on each page until it reaches the exclusive stop. All steps on a live page strictly advance. -/
section
variable {w : Plan} {a b : Cursor} {i u : ℕ}

def Proper (w : Plan) := ∀ p < pages w, start w p < stop w p

theorem succ (w : Plan) (p : ℕ) : start w (p+1) = stop w p := by simp [start]

theorem Valid.before (r : Valid w a) (v : a.1 < pages w) :
    a.2 < stop w a.1 := by simpa [v] using r.2.2

theorem Valid.strict (r : Valid w a) (v : a.1 < pages w) :
    a.2 < boundary w a := by
  rcases (earliest w a).hit with e|⟨i,_,u,e⟩
  · exact e.symm ▸ r.before v
  rw [e]
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp u).2

theorem Valid.advance (r : Valid w a) (d : Proper w) : Valid w (next w a) := by
  rw [next]
  split
  next v =>
    have t := r.strict v
    have l := (earliest w a).limit
    split
    next e =>
      rw [e,← succ]
      refine ⟨v,le_rfl,?_⟩
      split
      · exact d _ (by assumption)
      · rfl
    next e =>
      refine ⟨v.le,r.2.1.trans t.le,?_⟩
      simpa [v] using lt_of_le_of_ne l e
  exact r

theorem valid (d : Proper w) (j : ℕ) : Valid w (pos w j) := by
  induction j with
  | zero =>
    refine ⟨Nat.zero_le _,le_rfl,?_⟩
    change if 0 < pages w then 0 < stop w 0 else 0 = start w 0
    split
    · exact d _ (by assumption)
    · rfl
  | succ j ih => exact ih.advance d

theorem forward (d : Proper w) (j : ℕ) (v : (pos w j).1 < pages w) :
    (pos w j).2 < (pos w (j+1)).2 ∧ (pos w (j+1)).2 = boundary w (pos w j) := by
  change _ < (next w (pos w j)).2 ∧ (next w (pos w j)).2 = _
  rw [next,ite_eq_left v]
  exact ⟨(valid d _).strict v,rfl⟩

theorem ordered (d : Proper w) (v : j ≤ k) :
    (pos w j).1 ≤ (pos w k).1 ∧ (pos w j).2 ≤ (pos w k).2 := by
  induction k,v using Nat.le_induction with
  | base => exact ⟨le_rfl,le_rfl⟩
  | succ k _ ih =>
    change _ ≤ (next w (pos w k)).1 ∧ _ ≤ (next w (pos w k)).2
    rw [next]
    split
    next v =>
      refine ⟨?_,ih.2.trans ((valid d _).strict v).le⟩
      split
      · exact ih.1.trans (Nat.le_succ _)
      · exact ih.1
    exact ih

/-! A split can be charged to the coarse end or the unique entry of a changing axis. Counting points also handles simultaneous entries. -/
def Internal (w : Plan) (p i : ℕ) :=
  p < pages w ∧ start w p < enter w p i ∧ enter w p i < stop w p

def Once (w : Plan) := ∀ i ∈ live w, ∀ p q, Internal w p i → Internal w q i → p = q

theorem Once.assign (y : Once w) :
    ∃ f : ℕ → ℕ, ∀ i ∈ live w, ∀ p, Internal w p i → f i = enter w p i := by
  classical
  refine ⟨fun i => if u : ∃ p, Internal w p i then enter w u.choose i else 0,?_⟩
  intro i v p t
  have a : ∃ q, Internal w q i := ⟨p,t⟩
  dsimp only
  rw [dite_eq_left a,y i v _ p a.choose_spec t]

theorem Once.cover (y : Once w) (d : Proper w) :
    ∃ B : Finset ℕ, B.card ≤ fuel w ∧
      ∀ j, (pos w j).1 < pages w → (pos w (j+1)).2 ∈ B := by
  obtain ⟨f,g⟩ := y.assign
  refine ⟨(range (pages w)).image (stop w) ∪ (live w).image f,?_,?_⟩
  · rw [fuel_eq]
    exact (card_union_le _ _).trans (Nat.add_le_add
      (card_image_le.trans_eq (card_range _)) card_image_le)
  intro j v
  rw [(forward d j v).2]
  rcases (earliest w (pos w j)).limit.eq_or_lt with e|l
  · exact mem_union_left _ (mem_image.mpr ⟨_,mem_range.mpr v,e.symm⟩)
  rcases (earliest w (pos w j)).hit with t|⟨i,u,b,t⟩
  · exact (l.ne t).elim
  have i' := Bool.and_eq_true_iff.mp b
  have c : i ∈ live w := mem_filter.mpr ⟨mem_range.mpr u,i'.1⟩
  apply mem_union_right
  refine mem_image.mpr ⟨i,c,(g i c _ ⟨v,?_,t ▸ l⟩).trans t.symm⟩
  exact (valid d _).2.1.trans_lt (of_decide_eq_true i'.2)

theorem finish (d : Proper w) (y : Once w) : (pos w (fuel w)).1 = pages w := by
  apply le_antisymm (valid d _).1
  by_contra! c
  obtain ⟨B,l,r⟩ := y.cover d
  have a (j) (v : j ≤ fuel w) := (ordered d v).1.trans_lt c
  have b (i j) (s : i < j) (v : j ≤ fuel w) :
      (pos w (i+1)).2 < (pos w (j+1)).2 :=
    (ordered d s).2.trans_lt (forward d j (a j v)).1
  have u : fuel w + 1 ≤ B.card := by
    rw [← card_range (fuel w+1)]
    apply card_le_card_of_injOn (fun i => (pos w (i+1)).2)
    · intro i e
      exact r _ (a _ (Nat.le_of_lt_succ (mem_range.mp e)))
    intro i v j t eq
    rcases lt_trichotomy i j with g|g|g
    · exact ((b _ _ g (Nat.le_of_lt_succ (mem_range.mp t))).ne eq).elim
    · exact g
    exact ((b _ _ g (Nat.le_of_lt_succ (mem_range.mp v))).ne eq.symm).elim
  omega

/-! A forward scan stores the page and first position of each subrun, including its right sentinel. It does not scan the uncompressed job. -/
abbrev Table := ℕ × Mem Cursor

def note (w : Plan) (k : ℕ) (d : Table) : Table :=
  (if (d.2 k).1 < pages w then k+1 else d.1, store d.2 (k+1) (next w (d.2 k)))

def log (w : Plan) := scan ((0,fun _ => (0,0)) : Table) (note w)

def table (w : Plan) := log w (fuel w)

def cut (d : Table) (k : ℕ) := (d.2 k).2

def len (d : Table) (k : ℕ) := cut d (k+1) - cut d k - 1

theorem read (w : Plan) (v : i ≤ k) : (log w k).2 i = pos w i := by
  induction k generalizing i with
  | zero =>
    have : i = 0 := by omega
    subst i
    rfl
  | succ k ih =>
    change store (log w k).2 (k+1) (next w ((log w k).2 k)) i = _
    by_cases l : i = k+1
    · subst i
      rw [store_same,ih le_rfl]
      rfl
    rw [store_other _ _ l]
    exact ih (by omega)

theorem seen (d : Proper w) (k : ℕ) :
    (log w k).1 ≤ k ∧ pos w (log w k).1 = pos w k ∧
      ∀ j < (log w k).1, (pos w j).1 < pages w := by
  induction k with
  | zero => exact ⟨le_rfl,rfl,by simp [log,scan]⟩
  | succ k ih =>
    change (note w k (log w k)).1 ≤ _ ∧ _
    simp only [show log w (k+1) = note w k (log w k) from rfl,note,read w le_rfl]
    split
    next h =>
      exact ⟨le_rfl,rfl,fun j t => (ordered d (Nat.le_of_lt_succ t)).1.trans_lt h⟩
    next h =>
      refine ⟨ih.1.trans (Nat.le_succ _),ih.2.1.trans ?_,ih.2.2⟩
      change _ = next w (pos w k)
      rw [next,ite_eq_right h]

/-! Exact endpoints, original page number, and membership stability for the chosen axes on every subrun. -/
structure Slice (w : Plan) (d : Table) (k : ℕ) : Prop where
  page : (d.2 k).1 < pages w
  lower : start w (d.2 k).1 ≤ cut d k
  upper : cut d (k+1) ≤ stop w (d.2 k).1
  add : cut d (k+1) = cut d k + (len d k + 1)
  stable : ∀ i < width w, active w i = true → ∀ t ≤ len d k,
    enter w (d.2 k).1 i ≤ cut d k + t ↔ enter w (d.2 k).1 i ≤ cut d k

structure Exact (w : Plan) (d : Table) : Prop where
  count : d.1 ≤ fuel w
  zero : cut d 0 = 0
  last : cut d d.1 = start w (pages w)
  walk : ∀ k < d.1, Slice w d k

theorem exact_table (d : Proper w) (u : Once w) : Exact w (table w) := by
  obtain ⟨a,b,c⟩ := seen d (fuel w)
  have h (j) (e : j ≤ (table w).1) : (table w).2 j = pos w j := read _ (e.trans a)
  have f := finish d u
  refine ⟨a,?_,?_,?_⟩
  · rw [cut,h _ (Nat.zero_le _)]
    rfl
  · rw [cut,h _ le_rfl,table,b]
    have z := (valid d (fuel w)).2.2
    simpa [f] using z
  intro k v
  have t : (pos w k).1 < pages w := c _ v
  obtain ⟨r,l⟩ := forward d k t
  change (pos w k).2 < (pos w k.succ).2 at r
  change (pos w k.succ).2 = boundary w (pos w k) at l
  have q := earliest w (pos w k)
  refine ⟨?_,?_,?_,?_,?_⟩
  · rwa [h _ v.le]
  · rw [cut,h _ v.le]
    exact (valid d _).2.1
  · rw [cut,h _ v,h _ v.le,l]
    exact q.limit
  · simp only [len,cut,h _ v,h _ v.le]
    omega
  intro i e m j y
  simp only [len,cut,h _ v,h _ v.le] at y ⊢
  by_cases s : (pos w k).2 < enter w (pos w k).1 i
  · have z := q.lower i e (by simp [eligible,m,s])
    omega
  omega

end

end NR53.Postorder.Split
