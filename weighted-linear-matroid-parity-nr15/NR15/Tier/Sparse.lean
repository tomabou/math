import NR15.Tier.LayoutCost
import NR53.ScanIds

/-!
Sparse support enumeration. A list may contain repeats and the program
never scans all problem pairs when compacting a subbatch.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Sparse
open NR53 NR15.Tier.Stream Finset

abbrev Bag := Index × Mem Bool

def nil : Bag := (blank,fun _ => false)
def touched (N : ℕ) (L : Ids) : Finset (Fin N) :=
  univ.filter (fun j => ∃ i, i < L.1 ∧ L.2 i = j.val)

theorem mem_touch {N : ℕ} {L : Ids} {j : Fin N} :
    j ∈ touched N L ↔ ∃ i, i < L.1 ∧ L.2 i = j.val := by simp [touched]

def put (N : ℕ) (c : Bag) (k : ℕ) : Bag :=
  if k < N then
    if c.2 k then c else (append c.1 k,store c.2 k true)
  else c

def add (N : ℕ) (c : Bag) (L : Ids) :=
  NR53.scan c (fun i s => put N s (L.2 i)) L.1

def tabulate (N : ℕ) (L : Ids) := (add N nil L).2

def Valid (N : ℕ) (c : Bag) := Indexed c.2 N c.1
def support (N : ℕ) (c : Bag) := ids N c.2

variable {N : ℕ} {c : Bag} {s : Finset (Fin N)} {L : Ids}

theorem nil_valid (N : ℕ) : Valid N nil := by constructor <;> simp [nil,blank]

theorem nil_support (N : ℕ) : support N nil = ∅ := by ext; simp [support,nil]

theorem Valid.size (h : Valid N c) : c.1.1 = (support N c).card := slot_card h

theorem Valid.put (h : Valid N c) (k : ℕ) : Valid N (put N c k) := by
  unfold Sparse.put
  split
  next hk =>
    split
    · exact h
    next none =>
      change Indexed (store c.2 k true) N (append c.1 k)
      change Indexed c.2 N c.1 at h
      constructor
      · intro i hi
        change i < c.1.1+1 at hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with p|rfl
        · obtain ⟨a,b,d⟩ := h.lower _ p
          have ne : c.1.2.1 i ≠ k := fun e => none (e ▸ b)
          simp only [append,store_other _ _ p.ne,store_other _ _ ne]
          exact ⟨a,b,d⟩
        · simp [append,hk]
      · intro j hj e
        by_cases t : j = k
        · simp [append,t]
        rw [store_other _ _ t] at e
        obtain ⟨a,b⟩ := h.upper j hj e
        simp only [append,store_other _ _ t,store_other _ _ a.ne]
        exact ⟨Nat.lt_succ_of_lt a,b⟩
  · exact h

theorem put_mem (N : ℕ) (c : Bag) (k : ℕ) (j : Fin N) :
    j ∈ support N (put N c k) ↔ j ∈ support N c ∨ k = j.val := by
  simp only [support,mem_ids,put]
  split
  next h =>
    split
    next yes =>
      exact iff_of_eq (propext ⟨Or.inl,fun e => e.elim id (fun eq => eq ▸ yes)⟩)
    · by_cases t : j.val = k
      · simp [t]
      · simp [store_other _ _ t,Ne.symm t]
  next h =>
    have e : k ≠ j.val := fun e => h (e.symm ▸ j.isLt)
    simp [e]

theorem Valid.add (h : Valid N c) (L : Ids) : Valid N (add N c L) := by
  rcases L with ⟨m,L⟩
  induction m with
  | zero => exact h
  | succ m ih => exact ih.put _

theorem add_support (N : ℕ) (c : Bag) (L : Ids) :
    support N (add N c L) = support N c ∪ touched N L := by
  rcases L with ⟨m,L⟩
  induction m with
  | zero => ext; simp [add,NR53.scan,mem_touch]
  | succ m ih =>
    change support N (put N (add N c (m,L)) (L m)) = _
    ext j
    rw [put_mem,ih,mem_union,mem_union,mem_touch,mem_touch]
    simp only [Nat.lt_succ_iff_lt_or_eq]
    constructor
    · rintro ((a|⟨i,r,w⟩)|e)
      · exact Or.inl a
      · exact Or.inr ⟨i,Or.inl r,w⟩
      · exact Or.inr ⟨m,Or.inr rfl,e⟩
    · rintro (a|⟨i,(r|rfl),w⟩)
      · exact Or.inl (Or.inl a)
      · exact Or.inl (Or.inr ⟨i,r,w⟩)
      · exact Or.inr w

theorem tabulate_eq (N : ℕ) (L : Ids) (j : Fin N) :
    tabulate N L j.val = Incidence.bits (touched N L) j := by
  have e : support N (add N nil L) = touched N L := by
    rw [add_support,nil_support,empty_union]
  have p := Finset.ext_iff.mp e j
  simp only [support,mem_ids] at p
  simp [Incidence.bits,tabulate,← p]

end NR15.Tier.Sparse
