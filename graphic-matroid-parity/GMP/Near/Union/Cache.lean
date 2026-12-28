import GMP.Near.Union.Interface

/-!
# Persistent three-way assertions

Code zero is unknown, code one is empty, and code d+1 for d>0 is
monochromatic in the current color of reference d. A monochromatic
certificate remains valid when the last row is deleted.
-/

namespace GMP.Near.Union

open GMP.Cluster GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode

def slots (g : Graph) (L : ℕ) := L*(count g+1)
def address (g : Graph) (l u : ℕ) := l*(count g+1)+u
def tag (g : Graph) (a : Cache) (l u : ℕ) := load a (address g l u)
def put (g : Graph) (a : Cache) (l u code : ℕ) := a.setIfInBounds (address g l u) code

def score (v : ℕ) := if v = 0 then 2 else if v = 1 then 0 else 1

def credit (a : Cache) := ∑ j ∈ Finset.range a.size, score (load a j)

variable {E : Type}

structure Assert (W : World E) (l u v : ℕ) : Prop where
  ref : v ≤ W.references+1
  meaning : ∀ i, W.Inside l u i → v ≠ 0 → 1 < v ∧ W.color i = W.key (v-1)

structure Stored (W : World E) (a : Cache) : Prop where
  size : a.size = slots W.g W.copies
  ok : ∀ l, l < W.copies → ∀ u, Valid (count W.g) u → Assert W l u (tag W.g a l u)

def Blocked (W : World E) (d v : ℕ) :=
  v = 1 ∨ (1 < v ∧ 0 < d ∧ W.key (v-1) = W.key d)

def advance (d v : ℕ) := if v = 0 then d+1 else 1

variable {W U : World E} {a : Cache} {g : Graph} {l u v d t i j L : ℕ}

theorem address_lt (hl : l < L) (hu : Valid (count g) u) :
    address g l u < slots g L := by
  unfold address slots
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_right _ hl)
  rw [Nat.succ_mul]
  exact Nat.add_lt_add_left (Nat.lt_succ_of_le hu.2) _

theorem address_injective (hu : Valid (count g) u) (hv : Valid (count g) v)
    (eq : address g l u = address g t v) : l = t ∧ u = v := by
  have lt := Nat.lt_succ_of_le hu.2
  have small := Nat.lt_succ_of_le hv.2
  have first := congrArg (fun i => i/(count g+1)) eq
  have second := congrArg (fun i => i%(count g+1)) eq
  simp only [address,Nat.mul_comm l _,Nat.mul_comm t _,Nat.mul_add_div (Nat.succ_pos _),
    Nat.div_eq_of_lt lt,Nat.div_eq_of_lt small,Nat.add_zero] at first
  simp only [address,Nat.mul_comm l _,Nat.mul_comm t _,Nat.mul_add_mod,Nat.mod_eq_of_lt lt,
    Nat.mod_eq_of_lt small] at second
  exact ⟨first,second⟩

theorem Assert.later (s : Assert W l u v) (h : Advances W U) : Assert U l u v := by
  have ref := s.ref
  have age := h.references
  refine ⟨by omega,?_⟩
  intro i member nz
  obtain ⟨big,eq⟩ := s.meaning i (h.inside member) nz
  exact ⟨big,h.merge i _ (by omega) eq⟩

theorem Stored.later (s : Stored W a) (h : Advances W U) : Stored U a := by
  refine ⟨by rw [h.graph,h.copies,s.size],?_⟩
  intro l hl u hu
  rw [h.graph] at hu ⊢
  rw [h.copies] at hl
  exact (s.ok _ hl _ hu).later h

theorem Assert.blocked (s : Assert W l u v) (b : Blocked W d v) : ∀ i, ¬ W.Wants l d u i := by
  rintro i ⟨found,allow⟩
  rcases b with rfl|⟨lt,pos,eq⟩
  · exact (Nat.lt_irrefl 1 (s.meaning _ found (by decide)).1).elim
  have id := (s.meaning _ found (by omega)).2
  exact (allow.resolve_left pos.ne') (id.trans eq)

theorem Assert.miss (s : Assert W l u v) (hd : d ≤ W.references)
    (no : ¬Blocked W d v) (failed : ∀ i, ¬W.Wants l d u i) :
    Assert W l u (advance d v) := by
  refine ⟨by unfold advance; split <;> omega,?_⟩
  intro i found _
  have nz : d ≠ 0 := fun eq => failed i ⟨found,.inl eq⟩
  have id : W.color i = W.key d := by
    by_contra neq
    exact failed i ⟨found,.inr neq⟩
  by_cases zero : v = 0
  · rw [advance,ite_eq_left zero,Nat.add_sub_cancel]
    exact ⟨by omega,id⟩
  have old := s.meaning _ found zero
  exact (no (.inr ⟨old.1,Nat.pos_of_ne_zero nz,old.2.symm.trans id⟩)).elim

theorem drops (no : ¬Blocked W d v) : score (advance d v) < score v := by
  have ne : v ≠ 1 := fun eq => no (.inl eq)
  by_cases zero : v = 0
  · subst v
    cases d <;> simp [advance,score]
  simp [advance,score,zero,ne]

theorem Stored.zero (W : World E) : Stored W (Array.replicate (slots W.g W.copies) 0) := by
  refine ⟨Array.size_replicate,?_⟩
  intro l hl u hu
  have lt := address_lt hl hu
  simp only [tag,load,Array.getElem?_replicate,ite_eq_left lt,Option.getD_some]
  exact ⟨Nat.zero_le _,fun _ _ ne => (ne rfl).elim⟩

theorem get_put (lt : i < a.size) : load (a.setIfInBounds i v) i = v := by
  simp [load,lt]

theorem other_put (ne : i ≠ j) : load (a.setIfInBounds i v) j = load a j := by
  simp [load,ne]

theorem Stored.write (s : Stored W a) (hl : l < W.copies) (hu : Valid (count W.g) u)
    (valid : Assert W l u v) : Stored W (put W.g a l u v) := by
  have lt := (address_lt hl hu).trans_eq s.size.symm
  refine ⟨Array.size_setIfInBounds.trans s.size,?_⟩
  intro t ht i hi
  unfold tag put
  by_cases eq : address W.g l u = address W.g t i
  · obtain ⟨rfl,rfl⟩ := address_injective hu hi eq
    rw [get_put lt]
    exact valid
  rw [other_put eq]
  exact s.ok _ ht _ hi

end GMP.Near.Union
