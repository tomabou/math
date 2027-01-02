import NR15.Tier.TnSort
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chamber.Desk.Clock
open NR53 Front Front.Archive Classical
variable {F : Type} [Field F] [DecidableEq F] {i j k n t m : ℕ}
  {v : Mem ℕ} {a : Ids} {q : Mem ℤ} {H : ℕ → Prop}
  {I : Type*} {T : I → ℝ}
set_option maxHeartbeats 600000
open NR15.Flag

def item (q : Mem ℤ) (n : ℕ) (i : ℕ) := (q (Merge.sort q n i)).toNat

def unique (n : ℕ) (q : Mem ℤ) := collect (item q n) n

structure Ordered (n : ℕ) (q : Mem ℤ) (a : Ids) : Prop where
  bound : a.1 ≤ n
  occ : ∀ t, (∃ i < a.1, a.2 i = t) ↔ ∃ i < n, (q i).toNat = t
  strict : ∀ i j, i < j → j < a.1 → a.2 i < a.2 j

theorem unique_ok (n : ℕ) (q : Mem ℤ) : Ordered n q (unique n q) := by
  have e : Ascending (item q n) n (unique n q) :=
    ascending (fun i j p u => Int.toNat_le_toNat (Merge.up _ _ _ _ (Nat.zero_le i) p u))
  have s := Merge.perm q n
  refine ⟨e.bound,?_,e.strict⟩
  intro t
  constructor
  · rintro ⟨i,w,rfl⟩
    obtain ⟨j,m,t⟩ := e.valid _ w
    exact ⟨_,s.inside _ m,t.symm⟩
  rintro ⟨i,w,rfl⟩
  obtain ⟨j,m,rfl⟩ := s.covers _ w
  exact e.cover _ m

theorem pay_unique (a : I → ℕ × Mem ℤ) :
    Paid F a (fun i => unique (a i).1 (a i).2) (fun i => Merge.price (a i).1) := by
  have p : Fixed F (fun x : ((ℕ × Mem ℤ) × Mem ℕ) => x.1.1) := by wireStep
  have b : Fixed F (fun _ : ((ℕ × Mem ℤ) × Mem ℕ) => ((0,fun _ => 0) : Ids)) := by wireStep
  have f : Fixed F (fun x : (((ℕ × Mem ℤ) × Mem ℕ) × ℕ) × Ids =>
      insert x.2 (x.1.1.1.2 (x.1.1.2 x.1.2)).toNat) := by wireStep
  have y := Paid.input (F:=F) (a:=a) (T:=fun i => Merge.price (a i).1)
  exact (y.pair Merge.paid_sort).seq
    (p.payScan b f _ (fun _ => Merge.floor _) (fun _ => Merge.base _))

def count (a : Ids) (t : ℕ) := cut a.1 (fun j => decide (t ≤ a.2 j))

theorem pay_count (a : I → Ids × ℕ) :
    Paid F a (fun i => count (a i).1 (a i).2) (fun i => (logFactor (a i).1.1 : ℝ)) := by
  unfold count
  exact pay_cut (m:=fun x : Ids × ℕ => x.1.1) (p:=fun x j => decide (x.2 ≤ x.1.2 j)) a
    Fixed.var.fst.fst (by wireStep)

theorem Ordered.split (e : Ordered n q a) (t : ℕ) :
    Split a.1 (fun j => decide (t ≤ a.2 j)) (count a t) := by
  refine split_of_monotone ?_
  intro i j v u w
  rcases v.eq_or_lt with rfl|l
  · exact w
  exact decide_eq_true ((of_decide_eq_true w).trans (e.strict _ _ l u).le)

theorem Ordered.start (e : Ordered n q a) : count a 0 = 0 :=
  Split.exact ⟨Nat.zero_le _,by simp,fun _ _ _ => decide_eq_true (Nat.zero_le _)⟩

theorem Ordered.at_entry (e : Ordered n q a) (l : i < a.1) (p : a.2 i = t) :
    count a t = i ∧ count a (t+1) = i+1 := by
  subst t
  constructor
  · exact Split.exact ⟨l.le,fun _ v => decide_eq_false (e.strict _ _ v l).not_ge,
      fun _ w r => decide_eq_true (w.eq_or_lt.elim (fun t => (congrArg a.2 t).le)
        (fun t => (e.strict _ _ t r).le))⟩
  apply Split.exact
  refine ⟨l,?_,fun _ w r => decide_eq_true (e.strict _ _ w r)⟩
  intro j h
  rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl|u
  · exact decide_eq_false (Nat.not_succ_le_self _)
  exact decide_eq_false (by have := e.strict _ _ u l;omega)

theorem Ordered.missing (e : Ordered n q a) (p : ¬ ∃ i < a.1, a.2 i = t) :
    count a (t+1) = count a t := by
  have u := e.split t
  refine Split.exact ⟨u.bound,?_,?_⟩
  · intro i b
    exact decide_eq_false (fun r => (of_decide_eq_false (u.before _ b))
      ((Nat.le_succ _).trans r))
  intro i b h
  exact decide_eq_true (lt_of_le_of_ne (of_decide_eq_true (u.after i b h))
    (fun w => p ⟨i,h,w.symm⟩))

end NR15.Chamber.Desk.Clock

