import NR53.Preimages
import NR53.AlarmContacts

/-! P.24 local incidence tables. Deduplication uses one boolean per ordered pair with a false default. No table clearing pass or bulk comparison is performed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j r s t l h : ℕ}

section

abbrev Shelf := Ids × Mem Bool
abbrev Index := Mem Shelf

def blank : Shelf := ((0,fun _ => 0),fun _ => false)
def base : Index := fun _ => blank

def hit (a : Shelf) (j : ℕ) := ∃ i < a.1.1, a.1.2 i = j
def Unique (a : Shelf) :=
  ∀ i < a.1.1, ∀ j < a.1.1, a.1.2 i = a.1.2 j → i = j
def Exact (a : Shelf) := Unique a ∧ ∀ j, a.2 j = true ↔ hit a j

def enter (a : Shelf) (j : ℕ) : Shelf :=
  if a.2 j then a else (pushId j a.1,store a.2 j true)

variable {a : Shelf} {q : Index}

theorem blank_exact : Exact blank := by simp [Exact,Unique,hit,blank]

theorem appended (a : Shelf) (i j : ℕ) :
    hit (pushId i a.1,store a.2 i true) j ↔ hit a j ∨ j = i := by
  simp only [hit,pushId,Nat.exists_lt_succ_right,store_same]
  rw [eq_comm (a:=i)]
  exact or_congr (exists_congr fun k => and_congr_right fun h => by
    rw [store_other _ _ h.ne]) Iff.rfl

theorem Exact.enter_hit (e : Exact a) (i j : ℕ) :
    hit (enter a i) j ↔ hit a j ∨ j = i := by
  unfold enter
  split
  next h =>
    exact ⟨Or.inl,fun u => u.elim id (fun y => y.symm ▸ (e.2 _).mp h)⟩
  · exact appended _ _ _

theorem Exact.enter (e : Exact a) (k : ℕ) : Exact (Reserve.enter a k) := by
  unfold Reserve.enter
  split
  · exact e
  next h =>
    have v := mt (e.2 k).mpr h
    constructor
    · intro i b j d t
      simp only [pushId,store] at b d t
      split_ifs at t
      · omega
      · exact False.elim (v ⟨j,by omega,t.symm⟩)
      · exact False.elim (v ⟨i,by omega,t⟩)
      · exact e.1 i (by omega) j (by omega) t
    · intro j
      rw [appended]
      by_cases g : j = k <;> simp [store,g,e.2]

theorem enter_len (a : Shelf) (i : ℕ) :
    a.1.1 ≤ (enter a i).1.1 ∧ (enter a i).1.1 ≤ a.1.1 + 1 := by
  unfold enter
  split <;> simp [pushId]

end

/-! Each unordered reservation appends at most one name at either endpoint. The potential is valid on any finite collection of endpoint names, with no dependence on the size of their address space. -/
section
variable {q q' q'' : Index} {a : Shelf} {W : Finset ℕ}

def degree (q : Index) (i : ℕ) := (q i).1.1
def nearby (q : Index) (i j : ℕ) := hit (q i) j
def pair (q : Index) (i j : ℕ) := nearby q i j ∧ nearby q j i
def Good (q : Index) := ∀ i, Exact (q i)

def one (q : Index) (i j : ℕ) := store q i (enter (q i) j)
def add (q : Index) (i j : ℕ) := one (one q i j) j i

structure More (q q' : Index) (t : ℕ) : Prop where
  good : Good q → Good q'
  keep : ∀ i j, Good q → nearby q i j → nearby q' i j
  bigger : ∀ i, degree q i ≤ degree q' i
  total : ∀ W : Finset ℕ, ∑ i ∈ W, degree q' i ≤ (∑ i ∈ W, degree q i) + t

theorem good_base : Good base := fun _ => blank_exact
theorem More.refl (q : Index) : More q q 0 :=
  ⟨id,fun _ _ _ => id,fun _ => le_rfl,fun _ => le_rfl⟩

theorem More.trans (a : More q q' t) (b : More q' q'' h) : More q q'' (t+h) :=
  ⟨b.good ∘ a.good,fun i j u => b.keep i j (a.good u) ∘ a.keep i j u,
    fun i => (a.bigger i).trans (b.bigger i),fun W =>
      (b.total W).trans ((Nat.add_le_add_right (a.total W) h).trans_eq (Nat.add_assoc ..))⟩

theorem More.pair (a : More q q' t) (u : Good q) (l : Reserve.pair q i j) :
    Reserve.pair q' i j := ⟨a.keep i j u l.1,a.keep j i u l.2⟩

theorem one_hit (g : Good q) (i j k l : ℕ) :
    nearby (one q i j) k l ↔ nearby q k l ∨ k = i ∧ l = j := by
  by_cases e : k = i
  · subst k;simp [one,nearby,(g _).enter_hit]
  simp [one,nearby,store_other _ _ e,e]

theorem add_hit (g : Good q) (i j : ℕ) : pair (add q i j) i j := by
  have t : Good (one q i j) := by
    intro k
    by_cases e : k = i
    · subst k;rw [one,store_same];exact (g i).enter j
    simp [one,store_other _ _ e,g k]
  simp [pair,add,one_hit t,one_hit g]

theorem one_more (q : Index) (i j : ℕ) : More q (one q i j) 1 := by
  constructor
  · intro g k
    unfold one store
    split
    · exact (g i).enter _
    · exact g _
  · intro k l g r
    exact (one_hit g _ _ _ _).mpr (Or.inl r)
  · intro k
    by_cases e : k = i
    · subst k
      rw [degree,degree,one,store_same]
      exact (enter_len ..).1
    simp [degree,one,store_other _ _ e]
  · intro W
    have v : (∑ k ∈ W, degree (one q i j) k) ≤
        ∑ k ∈ W, (degree q k + if k = i then 1 else 0) := by
      apply sum_le_sum
      intro k _
      by_cases e : k = i
      · subst k;rw [degree,degree,one,store_same,ite_eq_left rfl]
        exact (enter_len ..).2
      simp [one,degree,e,store_other _ _ e]
    rw [sum_add_distrib] at v
    exact v.trans (Nat.add_le_add le_rfl (by simp;split <;> omega))

theorem add_more (q : Index) (i j : ℕ) : More q (add q i j) 2 :=
  (one_more q i j).trans (one_more _ j i)

/-! Dynamic insertion. The initial stream is the complete clock reply. A newly tested main coordinate or a pending allowed axis can be registered later, without replaying any previous insertions. -/
section
variable {d : Alarm.Record} {u : ℕ → ℕ × ℕ}

def spread (q : Index) (u : ℕ → ℕ × ℕ) :=
  scan q (fun i b => add b (u i).1 (u i).2)

theorem spread_more (q : Index) (u : ℕ → ℕ × ℕ) (n : ℕ) :
    More q (spread q u n) (2*n) := by
  induction n with
  | zero => exact More.refl _
  | succ n ih =>
    rw [Nat.mul_succ];exact ih.trans (add_more ..)

theorem spread_hit (b : Good q) (l : i < n) :
    pair (spread q u n) (u i).1 (u i).2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    have s := (spread_more q u n).good b
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with t|rfl
    · exact (add_more _ _ _).pair s (ih t)
    · exact add_hit s _ _

def first (m j : ℕ) := if j = m then 0 else j+1
def seed (m : ℕ) (d : Alarm.Record) :=
  spread base (fun i => (first m (Alarm.row (d.2 i)),Alarm.col (d.2 i)+1)) d.1
def count (m n j : ℕ) := if j < m then n+1 else m+1
def fan (m n j : ℕ) (q : Index) := spread q (fun i => (j+1,i)) (count m n j)

theorem seed_more (m : ℕ) (d : Alarm.Record) : More base (seed m d) (2*d.1) :=
  spread_more .. 
theorem fan_more (m n j : ℕ) (q : Index) : More q (fan m n j q) (2*count m n j) :=
  spread_more ..

theorem seed_hit {b : Bool} (e : Alarm.listed d (Alarm.directed b j i)) :
    pair (seed m d) (first m j) (i+1) := by
  obtain ⟨k,h,g⟩ := e
  let f (k : ℕ) := (first m (Alarm.row (d.2 k)),Alarm.col (d.2 k)+1)
  have r := spread_hit (u:=f) good_base h
  simp only [f,g,Alarm.row_directed,Alarm.col_directed] at r
  exact r

theorem pair.flip (e : pair q i j) : pair q j i := ⟨e.2,e.1⟩

theorem fan_hit (b : Good q) (l : i < count m n j) :
    pair (fan m n j q) (j+1) i :=
  spread_hit (u:=fun i => (j+1,i)) b l

theorem fan_zero (b : Good q) : pair (fan m n j q) (j+1) 0 :=
  fan_hit b (by unfold count;split <;> omega)

end

end

end NR53.Reserve
