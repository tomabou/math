import NR53.TournamentPaid

/-! An indexed row supports both extremum queries and a shareable Boolean mask of its occupied cells. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.PriorityTree.Index
open Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {X : Type}
  {n i j v k : ℕ} {s t : Finset ℕ} {p l f : Mem ℕ} {w : Mem (Mem ℕ)}

section

abbrev Row := Board × Mem Bool
variable {r : Row}

def blank : Row := (clear,fun _ => false)
def root (n : ℕ) (r : Row) := top n r.1
def assign (n : ℕ) (r : Row) (i v : ℕ) : Row :=
  (update n r.1 i v,store r.2 i (!(decide (v = 0))))

structure Holds (n : ℕ) (f : Mem ℕ) (r : Row) : Prop where
  valid : Valid n f r.1
  mask : ∀ i, r.2 i = true ↔ f i ≠ 0

theorem base (n : ℕ) : Holds n (fun _ => 0) blank := ⟨fresh n,by simp [blank]⟩

theorem Holds.set (h : Holds n f r) (b : i < n) (v : ℕ) :
    Holds n (store f i v) (assign n r i v) := by
  refine ⟨h.valid.set b v,?_⟩
  intro j
  by_cases e : j = i
  · simp [assign,e]
  simpa only [assign,store_other _ _ e] using h.mask j

theorem Holds.shows (h : Holds n f r) : Shows f (support n f) (root n r) := h.valid.shows

theorem Holds.has (h : Holds n f r) (t : f i ≠ 0) : i ∈ support n f :=
  mem_filter.mpr ⟨mem_range.mpr (lt_of_not_ge fun j => t (h.valid.small i j)),t⟩

theorem Holds.present (h : Holds n f r) (t : f i ≠ 0) :
    0 < key (root n r) ∧ key (root n r) ≤ f i ∧ i ≤ last (root n r) :=
  h.shows.order _ (h.has t)

theorem Holds.live (h : Holds n f r) (t : 0 < key (root n r)) :
    last (root n r) < n ∧ f (last (root n r)) ≠ 0 := by
  simpa only [support,mem_filter,mem_range] using (h.shows.pick t).2.2

theorem Holds.minimum (h : Holds n f r) (t : 0 < key (root n r)) :
    let j := winner (root n r)
    j < n ∧ f j ≠ 0 ∧ f j = key (root n r) := by
  obtain ⟨b,g,_⟩ := h.shows.pick t
  exact ⟨mem_range.mp (mem_filter.mp b).1,(mem_filter.mp b).2,g⟩

def rank (n : ℕ) (r : Row) :=
  if decide (key (root n r) = 0) then 0 else n - last (root n r)

theorem Holds.rank_live (h : Holds n f r) (t : 0 < key (root n r)) :
    0 < rank n r ∧ rank n r = n - last (root n r) := by
  simp [rank,t.ne',(h.live t).1]

theorem nonempty_of_rank (h : rank n r ≠ 0) : 0 < key (root n r) :=
  Nat.pos_of_ne_zero (fun e => h (by simp [rank,e]))

end

/-! The directory indexes nonempty rows by their largest occupied address. Replacing a whole row uses only the new root. -/
section

abbrev Table := Board × Mem Row
variable {r : Row} {R : Table}

def init : Table := (clear,fun _ => blank)
def priorities (n : ℕ) (a : Mem Row) := fun j => rank n (a j)
def install (n : ℕ) (R : Table) (j : ℕ) (r : Row) : Table :=
  (update n R.1 j (rank n r),store R.2 j r)
def write (n : ℕ) (R : Table) (j i v : ℕ) :=
  install n R j (assign n (R.2 j) i v)

structure Indexed (n : ℕ) (w : Mem (Mem ℕ)) (R : Table) : Prop where
  entry : ∀ j, Holds n (w j) (R.2 j)
  outside : Valid n (priorities n R.2) R.1

theorem start_table (n : ℕ) : Indexed n (fun _ _ => 0) init := by
  refine ⟨fun _ => base n,?_⟩
  have z : priorities n init.2 = fun _ => 0 := by
    funext j; rfl
  rw [z]
  exact fresh n

theorem Indexed.replace (h : Indexed n w R) (b : j < n) (e : Holds n f r) :
    Indexed n (store w j f) (install n R j r) := by
  constructor
  · intro k
    by_cases x : k = j
    · simp only [install,x,store_same]; exact e
    simpa only [install,store_other _ _ x] using h.entry k
  · have z : priorities n (install n R j r).2 = store (priorities n R.2) j (rank n r) := by
      funext k
      by_cases x : k = j
      · simp [priorities,install,x]
      simp [priorities,install,store_other _ _ x]
    rw [z]; exact h.outside.set b _

theorem Indexed.put (h : Indexed n w R) (b : j < n) (c : i < n) (v : ℕ) :
    Indexed n (store w j (store (w j) i v)) (write n R j i v) :=
  h.replace b ((h.entry j).set c v)

def head (n : ℕ) (R : Table) := top n R.1
def ready (n : ℕ) (R : Table) := !(decide (key (head n R) = 0))
def choice (n : ℕ) (R : Table) := winner (head n R)

theorem Indexed.shows (h : Indexed n w R) :
    Shows (priorities n R.2) (support n (priorities n R.2)) (head n R) := h.outside.shows

theorem Indexed.test (h : Indexed n w R) (e : w j i ≠ 0) :
    j ∈ support n (priorities n R.2) := by
  have t := ((h.entry j).rank_live ((h.entry j).present e).1).1.ne'
  exact mem_filter.mpr ⟨mem_range.mpr (lt_of_not_ge (fun y => t (h.outside.small j y))),t⟩

theorem Indexed.available (h : Indexed n w R) (e : w j i ≠ 0) : ready n R = true := by
  simp [ready,(h.shows.order _ (h.test e)).1.ne']

end

/-! The directory chooses a row containing a globally largest occupied column. Row numbers never serve as tie breakers for this property. -/
section
variable {R : Table}

theorem Indexed.selected (h : Indexed n w R) (e : ready n R = true) :
    let j := choice n R
    let b := last (root n (R.2 j))
    j < n ∧ b < n ∧ w j b ≠ 0 ∧ ∀ u a, w u a ≠ 0 → a ≤ b := by
  have l : 0 < key (head n R) := by simpa [ready,Nat.pos_iff_ne_zero] using e
  obtain ⟨v,y,_⟩ := h.shows.pick l
  obtain ⟨q,g⟩ := mem_filter.mp v
  have t := nonempty_of_rank g
  have z := h.entry (choice n R)
  have d := z.live t
  refine ⟨mem_range.mp q,d.1,d.2,?_⟩
  intro u a ha
  have c := (h.shows.order _ (h.test ha)).2.1
  rw [← y] at c
  have aa := (h.entry u).present ha
  have m := ((h.entry u).live aa.1).1
  have x := d.1
  change rank n (R.2 (choice n R)) ≤ rank n (R.2 u) at c
  rw [(z.rank_live t).2,((h.entry u).rank_live aa.1).2] at c
  exact aa.2.2.trans (by omega)

def row (p l : Mem ℕ) (s : Finset ℕ) (j i : ℕ) :=
  if i ∈ s ∧ p i = j then l i else 0

theorem cell : row p l s j i ≠ 0 ↔ i ∈ s ∧ p i = j ∧ l i ≠ 0 := by
  unfold row; split <;> simp_all

theorem empty_rows (n : ℕ) (p l : Mem ℕ) : Indexed n (row p l ∅) init := by
  have y : row p l ∅ = fun _ _ => 0 := by funext j i; simp [row]
  rw [y]; exact start_table n

theorem Indexed.adjoin (h : Indexed n (row p l s) R) (x : p i < n) (y : i < n) :
    Indexed n (row p l (insert i s)) (write n R (p i) i (l i)) := by
  have e : row p l (insert i s) = store (row p l s) (p i) (store (row p l s (p i)) i (l i)) := by
    funext j k
    by_cases d : k = i
    · subst k; by_cases v : j = p i
      · subst j; simp [row]
      simp [row,store_other _ _ v,Ne.symm v]
    by_cases v : j = p i
    · subst j; simp [row,d,store_other _ _ d]
    simp [row,d,store_other _ _ v]
  rw [e]; exact h.put x y _

end

/-! Filtering out, restoring, or relabelling a class of columns requires no enumeration of that class. -/
section
variable {R : Table} {r : Row} {p' l' : Mem ℕ}

theorem Indexed.relabel (h : Indexed n (row p l s) R)
    (e : ∀ i ∈ s, p i = p' i ∧ l i = l' i) : Indexed n (row p' l' s) R := by
  have g : row p l s = row p' l' s := by
    funext j i
    by_cases y : i ∈ s
    · simp [row,y,(e i y).1,(e i y).2]
    simp [row,y]
  rw [← g]; exact h

theorem Indexed.cut (h : Indexed n (row p l s) R) (b : j < n) :
    Indexed n (row p l (s.filter (fun i => p i ≠ j))) (install n R j blank) := by
  have g : row p l (s.filter (fun i => p i ≠ j)) = store (row p l s) j (fun _ => 0) := by
    funext k i
    by_cases y : k = j
    · subst k; by_cases u : p i = j <;> simp [row,u]
    by_cases u : p i = j <;> simp [row,store_other _ _ y,u,Ne.symm y]
  rw [g]; exact h.replace b (base n)

theorem Indexed.restore (h : Indexed n (row p l (s.filter (fun i => p i ≠ j))) R)
    (b : j < n) (e : Holds n (row p l s j) r) :
    Indexed n (row p l s) (install n R j r) := by
  have g : store (row p l (s.filter (fun i => p i ≠ j))) j (row p l s j) = row p l s := by
    funext k i
    by_cases y : k = j
    · subst k; rw [store_same]
    by_cases u : p i = j <;> simp [row,store_other _ _ y,u,Ne.symm y]
  exact g ▸ h.replace b e

end

/-! Logarithmic time for each directory operation. Computing and comparing the two scalar priorities is explicitly charged. -/
section
variable {T : ι → ℝ} {N J I V : X → ℕ} {R : X → Table} {Y : X → Row}

theorem fixed_blank : Fixed F (fun _ : X => blank) :=
  fixed_clear.pair (Fixed.bit false).empty

theorem fixed_init : Fixed F (fun _ : X => init) :=
  fixed_clear.pair fixed_blank.empty

theorem paid_assign (c : Fixed F N) (y : Fixed F Y) (u : Fixed F I) (v : Fixed F V)
    (a : ι → X) (h : Budget T) (g : ∀ i, (logFactor (N (a i)) : ℝ) ≤ T i) :
    Paid F a (fun i => assign (N (a i)) (Y (a i)) (I (a i)) (V (a i))) T :=
  (paid_update c y.fst u v a h g).pair ((y.snd.put u (v.eq (.num 0)).neg).paid a h)

theorem paid_rank (c : Fixed F N) (y : Fixed F Y)
    (a : ι → X) (h : Budget T) (g : ∀ i, (logFactor (N (a i)) : ℝ) ≤ T i) :
    Paid F a (fun i => rank (N (a i)) (Y (a i))) T := by
  have u := Fixed.var (F:=F) (X:=ℕ × Item)
  exact ((c.paid a h).pair (paid_top c y.fst a h g)).thenFixed
    ((u.snd.fst.fst.fst.eq (.num 0)).branch (.num 0) (u.fst.dec u.snd.snd.fst)) h

theorem paid_install (c : Fixed F N) (r : Fixed F R) (j : Fixed F J) (y : Fixed F Y)
    (a : ι → X) (h : Budget T) (g : ∀ i, (logFactor (N (a i)) : ℝ) ≤ T i) :
    Paid F a (fun i => install (N (a i)) (R (a i)) (J (a i)) (Y (a i))) T := by
  have q := (Fixed.var.paid a h).pair (paid_rank c y a h g)
  have u := Fixed.var (F:=F) (X:=X × ℕ)
  have o := q.seq (paid_update (u.fst.seq c) (u.fst.seq r).fst (u.fst.seq j) u.snd _ h g)
  exact o.pair ((r.snd.put j y).paid a h)

theorem paid_write (c : Fixed F N) (r : Fixed F R) (j : Fixed F J) (u : Fixed F I)
    (v : Fixed F V) (a : ι → X) (h : Budget T) (g : ∀ i, (logFactor (N (a i)) : ℝ) ≤ T i) :
    Paid F a (fun i => write (N (a i)) (R (a i)) (J (a i)) (I (a i)) (V (a i))) T := by
  have q := (Fixed.var.paid a h).pair (paid_assign c (r.snd.get j) u v a h g)
  have z := Fixed.var (F:=F) (X:=X × Row)
  exact q.seq (paid_install (z.fst.seq c) (z.fst.seq r) (z.fst.seq j) z.snd _ h g)

end

end NR53.PriorityTree.Index
