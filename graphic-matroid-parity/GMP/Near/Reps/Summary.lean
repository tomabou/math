import GMP.Near.Cell.Price

/-!
# Two positions of different colors suffice

Position indices are zero-based and the two slots carry successor
indices. A zero slot is empty. We prove the precise guarantee needed
under an arbitrary one-color exclusion, even if the excluded color
does not occur.
-/

namespace GMP.Near.Reps

open GMP.Near.Color

abbrev Picks := ℕ × ℕ

def Has (p : Picks) (i : ℕ) := p.1 = i+1 ∨ p.2 = i+1

def includeOne (s : Hue) (p : Picks) (j : ℕ) : Picks :=
  if j = 0 then p else
  if p.1 = 0 then (j,p.2) else
  if s (j-1) = s (p.1-1) then p else (p.1,j)

def unite (s : Hue) (p q : Picks) : Picks :=
  includeOne s (includeOne s p q.1) q.2

def Pass (s : Hue) (x : ℕ) (p : Picks) :=
  ∃ i, Has p i ∧ s i ≠ x

variable {s : Hue} {p q : Picks} {i j x : ℕ}

theorem source (h : Has (includeOne s p j) i) : Has p i ∨ j = i+1 := by
  unfold includeOne Has at *
  split_ifs at h <;> (try dsimp only at h) <;> tauto

theorem keep_pass (h : Pass s x p) (j : ℕ) : Pass s x (includeOne s p j) := by
  unfold includeOne
  split
  · exact h
  next nz =>
    split
    next e =>
      obtain ⟨i,t,ok⟩ := h
      exact ⟨i,Or.inr (t.resolve_left (by omega)),ok⟩
    next ne =>
      split
      · exact h
      next diff =>
        rcases eq_or_ne (s (p.1-1)) x with a|a
        · exact ⟨j-1,Or.inr (Nat.sub_add_cancel (by omega)).symm,a ▸ diff⟩
        exact ⟨p.1-1,Or.inl (Nat.sub_add_cancel (by omega)).symm,a⟩

theorem add_pass (p : Picks) (h : s i ≠ x) : Pass s x (includeOne s p (i+1)) := by
  simp only [includeOne,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
  split
  · exact ⟨i,Or.inl rfl,h⟩
  next ne =>
    split
    next eq =>
      exact ⟨p.1-1,Or.inl (Nat.sub_add_cancel (by omega)).symm,eq ▸ h⟩
    exact ⟨i,Or.inr rfl,h⟩

theorem unite_from (h : Has (unite s p q) i) : Has p i ∨ Has q i := by
  rcases source h with u|v
  · rcases source u with a|b
    · exact Or.inl a
    exact Or.inr (Or.inl b)
  exact Or.inr (Or.inr v)

theorem unite_pass (h : Pass s x p ∨ Pass s x q) : Pass s x (unite s p q) := by
  rcases h with a|⟨j,hj,ok⟩
  · exact keep_pass (keep_pass a _) _
  unfold unite
  rcases hj with a|a
  · rw [a]
    exact keep_pass (add_pass p ok) _
  rw [a]
  exact add_pass _ ok

end GMP.Near.Reps

/-!
# Two sparse words and lazily invalidated position labels

The first word is the color and the second is the time of its
last update. Old records touching the changed point become
permanently inaccessible even on a return to a previous color.
-/

namespace GMP.Near.Reps

open GMP.Cost GMP.Near.Color GMP.Near.Geo GMP.Near.Cell
open GMP.Near.Micro GMP.Near.Fixed GMP.Queries.Digit

def slots (p : Sparse) (i : ℕ) : Picks :=
  let a := 2*i
  let b := 2*i+1
  (Geo.read (p,a),Geo.read (p,b))

def write (p : Sparse) (i : ℕ) (q : Picks) : Sparse :=
  put (put p (2*i) q.1) (2*i+1) q.2

variable {p : Sparse} {i j n : ℕ} {q : Picks}

@[simp] theorem size_write : (write p i q).size = p.size := (put_size ..).trans (put_size ..)

theorem slots_hit (sz : p.size = 2*n) (hi : i < n) : slots (write p i q) i = q := by
  have small : 2*i < p.size := by omega
  have room : 2*i+1 < (put p (2*i) q.1).size := by rw [put_size]; omega
  simp only [slots,write,outside (Nat.succ_ne_self _),put_at small,put_at room]

theorem slots_keep (ne : i ≠ j) : slots (write p i q) j = slots p j := by
  simp only [slots,write,outside (show 2*i+1 ≠ 2*j by omega),
    outside (show 2*i+1 ≠ 2*j+1 by omega),outside (show 2*i ≠ 2*j by omega),
    outside (show 2*i ≠ 2*j+1 by omega)]

def slotsFormula : Formula Bit (fun v : Sparse × ℕ => slots v.1 v.2) := by
  fixed_formula [Geo.readFormula]

def edit : Edit (fun _ : ℕ × Picks => 0) (fun z => write z.2 z.1.1 z.1.2) := by
  let a : Formula Bit (fun z : (ℕ × Picks) × Sparse => (2*z.1.1,z.1.2.1)) := by fixed_formula
  let b : Formula Bit (fun z : (ℕ × Picks) × Sparse => (2*z.1.1+1,z.1.2.2)) := by fixed_formula
  exact (Edit.write (Code.fixed _ a)).pipe (Edit.write (Code.fixed _ b))

abbrev Palette := ℕ × Sparse

def empty (n : ℕ) : Palette := (0,Geo.blank (2*n))
def hue (p : Palette) (i : ℕ) := (slots p.2 i).1
def mark (p : Palette) (i : ℕ) := (slots p.2 i).2
def change (p : Palette) (i c : ℕ) : Palette := (p.1+1,write p.2 i (c,p.1+1))

structure Ready (n : ℕ) (p : Palette) : Prop where
  size : p.2.size = 2*n
  valid : ∀ i < n, hue p i ≤ n
  marked : ∀ i < n, mark p i ≤ p.1

variable {s t : Palette} {k c : ℕ}

theorem Ready.empty (n : ℕ) : Ready n (Reps.empty n) :=
  ⟨rfl,fun _ _ => Nat.zero_le _,fun _ _ => Nat.zero_le _⟩

theorem Ready.color (a : Ready n s) (hi : i < n) (c : ℕ) :
    hue (change s i c) i = c :=
  congrArg Prod.fst (slots_hit (q := (c,s.1+1)) a.size hi)

theorem Ready.stamp (a : Ready n s) (hi : i < n) (c : ℕ) :
    mark (change s i c) i = s.1+1 :=
  congrArg Prod.snd (slots_hit (q := (c,s.1+1)) a.size hi)

theorem hue_keep (ne : i ≠ j) : hue (change s i c) j = hue s j :=
  congrArg Prod.fst (slots_keep (p := s.2) (q := (c,s.1+1)) ne)

theorem mark_keep (ne : i ≠ j) : mark (change s i c) j = mark s j :=
  congrArg Prod.snd (slots_keep (p := s.2) (q := (c,s.1+1)) ne)

theorem Ready.next (a : Ready n s) (hi : i < n) (hc : c ≤ n) :
    Ready n (change s i c) := by
  refine ⟨size_write.trans a.size,?_,?_⟩
  · intro j hj
    rcases eq_or_ne i j with rfl|ne
    · exact (a.color hi c).trans_le hc
    exact (hue_keep ne).trans_le (a.valid j hj)
  intro j hj
  rcases eq_or_ne i j with rfl|ne
  · exact (a.stamp hi c).le
  exact (mark_keep ne).trans_le (Nat.le_succ_of_le (a.marked j hj))

theorem Ready.wrote (a : Ready n s) (hi : i < n) (c : ℕ) :
    Wrote n (hue s) (hue (change s i c)) i c := by
  intro j _
  by_cases e : j = i
  · subst j
    exact (a.color hi c).trans (ite_eq_left rfl).symm
  rw [hue_keep (Ne.symm e),ite_eq_right e]

end GMP.Near.Reps

/-!
# Representatives on an auxiliary segment tree
-/

namespace GMP.Near.Reps

open GMP.Near.Cell

def Inside (d : Chart) (p : Palette) (u : Node) (i : ℕ) :=
  i < Cell.length d ∧ covers (point d i) i u ∧ 0 < hue p i

structure Summary (d : Chart) (p : Palette) (u : Node) (q : Picks) : Prop where
  inside : ∀ i, Has q i → Inside d p u i
  choose : ∀ i, Inside d p u i → ∀ x, hue p i ≠ x → Pass (hue p) x q

def single (p : Palette) (i : ℕ) : Picks :=
  if hue p i = 0 then (0,0) else (i+1,0)

variable {d : Chart} {p : Palette} {u : Node} {q a b : Picks} {i j x c : ℕ}

theorem Summary.empty (d : Chart) (u : Node) :
    Summary d (Reps.empty (Cell.length d)) u (0,0) := by
  refine ⟨fun i h => False.elim ?_,fun i h => False.elim ?_⟩
  · simp [Has] at h
  exact (Nat.lt_irrefl 0) h.2.2

theorem Summary.single (p : Palette) (hi : i < Cell.length d)
    (position : covers (point d i) i u) (leaf : u.2.1 = 0) :
    Summary d p u (Reps.single p i) := by
  refine ⟨?_,?_⟩
  · intro j hj
    by_cases e : hue p i = 0
    · simp [Has,Reps.single,e] at hj
    simp [Has,Reps.single,e] at hj
    subst j
    exact ⟨hi,position,Nat.pos_of_ne_zero e⟩
  intro j h x ne
  have eq := ((at_bottom leaf).mp h.2.1.2).trans ((at_bottom leaf).mp position.2).symm
  subst j
  exact ⟨i,Or.inl (by simp [Reps.single,Nat.ne_of_gt h.2.2]),ne⟩

theorem left_inside (pos : 0 < u.2.1) (a : Inside d p (left u) i) : Inside d p u i :=
  ⟨a.1,(covers_child pos).mpr (Or.inl a.2.1),a.2.2⟩

theorem right_inside (pos : 0 < u.2.1) (a : Inside d p (right u) i) : Inside d p u i :=
  ⟨a.1,(covers_child pos).mpr (Or.inr a.2.1),a.2.2⟩

theorem Summary.branch (pos : 0 < u.2.1) (l : Summary d p (left u) a)
    (r : Summary d p (right u) b) : Summary d p u (unite (hue p) a b) := by
  refine ⟨?_,?_⟩
  · intro i h
    rcases unite_from h with h|h
    · exact left_inside pos (l.inside i h)
    exact right_inside pos (r.inside i h)
  intro i hi x ne
  apply unite_pass
  rcases (covers_child pos).mp hi.2.1 with h|h
  · exact Or.inl (l.choose _ ⟨hi.1,h,hi.2.2⟩ x ne)
  exact Or.inr (r.choose _ ⟨hi.1,h,hi.2.2⟩ x ne)

theorem away (miss : ¬covers (point d i) i u) (inside : covers (point d j) j u) : i ≠ j :=
  fun e => miss (e.symm ▸ inside)

theorem Summary.untouched (s : Summary d p u q)
    (miss : ¬covers (point d i) i u) (c : ℕ) :
    Summary d (change p i c) u q := by
  refine ⟨?_,?_⟩
  · intro j h
    obtain ⟨a,b,e⟩ := s.inside _ h
    exact ⟨a,b,(hue_keep (away miss b)).symm ▸ e⟩
  intro j h x ne
  have e : hue (change p i c) j = hue p j := hue_keep (away miss h.2.1)
  have a : Inside d p u j := ⟨h.1,h.2.1,e ▸ h.2.2⟩
  obtain ⟨k,hk,diff⟩ := s.choose _ a x (e ▸ ne)
  exact ⟨k,hk,(hue_keep (away miss (s.inside k hk).2.1)).trans_ne diff⟩

end GMP.Near.Reps
