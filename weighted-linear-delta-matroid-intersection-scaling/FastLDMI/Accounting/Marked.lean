import Std

/-!
  Exchange composition at fixed prices, for the D29 reset.
  Pair and terminal supports are Boolean masks.  The old physical oracle is
  arbitrary.  No antisymmetric matrix theorem is assumed inside the proofs.
  'advance' is reorientation of this oracle, with a positive fee for
  toggling any observed pair again.
-/

namespace LDMI.Check

abbrev Mask (α : Type) := α → Bool

namespace Mask

variable {α : Type}

def empty : Mask α := fun _ => false
def join (a b : Mask α) : Mask α := fun i => a i || b i
def toggle (a b : Mask α) : Mask α := fun i => xor (a i) (b i)
def disj (a b : Mask α) : Prop := ∀ i, a i = true → b i = false
def contains (a b : Mask α) : Prop := ∀ i, b i = true → a i = true
def active (a : Mask α) : Prop := ∃ i, a i = true

def sz (L : List α) (a : Mask α) : Nat := (L.filter a).length

theorem xor_eq_join {a b : Mask α} (h : disj a b) :
    toggle a b = join a b := by
  funext i
  specialize h i
  unfold toggle join
  cases he : a i <;> cases hf : b i <;> simp_all

theorem join_left (a b : Mask α) : contains (join a b) a := by
  intro i h
  simp [join,h]

theorem join_empty (a : Mask α) : join a empty = a := by
  funext i
  simp [join,empty]


theorem contains_trans {a b c : Mask α}
    (h : contains a b) (k : contains b c) : contains a c :=
  fun i hi => h i (k i hi)

theorem join_larger {a b : Mask α} (h : disj a b) (k : active b) :
    join a b ≠ a := by
  obtain ⟨i,hi⟩ := k
  intro he
  have hx := congrFun he i
  simp [join,hi] at hx
  specialize h i hx
  simp [hi] at h

theorem sz_join_le (L : List α) (a b : Mask α) :
    sz L (join a b) ≤ sz L a + sz L b := by
  unfold sz
  induction L with
  | nil => simp
  | cons i L ih =>
    cases ha : a i <;> cases hb : b i <;>
      simp [ join,ha,hb] at ih ⊢ <;> omega

end Mask

open Mask

variable {σ ρ : Type}

/-- The physical oracle at the current prices. Only nonnegative gaps of
admissible moves are required. Gaps may be rescaled to integers. -/
structure State (σ ρ : Type) where
  valid : Mask σ → Mask ρ → Prop
  gap : Mask σ → Mask ρ → Int
  dual : ∀ t d, valid t d → 0 ≤ gap t d

def State.tight (S : State σ ρ) (t : Mask σ) (d : Mask ρ) : Prop :=
  S.valid t d ∧ S.gap t d = 0

/-- Each reused pair contributes the same strictly positive amount. -/
def fee (L : List ρ) (d e : Mask ρ) : Nat :=
  sz L (fun i => d i && e i)


theorem no_fee {L : List ρ} (all : ∀ i, i ∈ L) {d e : Mask ρ}
    (h : fee L d e = 0) : disj d e := by
  intro i hd
  have hx : L.filter (fun j => d j && e j) = [] := by
    simpa [fee,sz] using h
  cases he : e i with
  | false => rfl
  | true =>
    have : i ∈ L.filter (fun j => d j && e j) := by
      exact List.mem_filter.mpr ⟨all i, by simp [he,hd]⟩
    simp [hx] at this

def State.advance (S : State σ ρ) (L : List ρ)
    (t : Mask σ) (d : Mask ρ) (a : Nat) : State σ ρ where
  valid := fun u e => disj t u ∧ S.valid (join t u) (toggle d e)
  gap := fun u e =>
    S.gap (join t u) (toggle d e) + (a : Int) * (fee L d e : Int)
  dual := by
    intro u e h
    exact Int.add_nonneg (S.dual _ _ h.2)
      (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))


variable {S : State σ ρ} {L : List ρ}
variable {t u : Mask σ} {d e : Mask ρ} {a : Nat}

theorem combined (all : ∀ i, i ∈ L) (pos : 0 < a)
    (next : (S.advance L t d a).tight u e) :
    disj t u ∧ disj d e ∧ S.tight (join t u) (join d e) := by
  rcases next with ⟨⟨ht,hv⟩,he⟩
  have hg := S.dual _ _ hv
  change S.gap (join t u) (toggle d e) +
    (a : Int) * (fee L d e : Int) = 0 at he
  have hzero : fee L d e = 0 := by
    apply Classical.byContradiction
    intro h
    have hh : 0 < (a : Int) * (fee L d e : Int) :=
      Int.mul_pos (by omega) (by omega)
    omega
  have hd := no_fee all hzero
  refine ⟨ht,hd,?_⟩
  rw [← xor_eq_join hd]
  exact ⟨hv,by simpa [hzero] using he⟩

def State.maximalAt (S : State σ ρ) (t : Mask σ) (d : Mask ρ) : Prop :=
  S.tight t d ∧ ∀ f, S.tight t f → contains f d → f = d


theorem no_neutral (all : ∀ i, i ∈ L) (pos : 0 < a)
    (maximal : S.maximalAt t d)
    (next : (S.advance L t d a).tight empty e) :
    ¬ active e := by
  obtain ⟨_,hd,h⟩ := combined all pos next
  rw [join_empty] at h
  intro k
  exact join_larger hd k (maximal.2 _ h (join_left d e))

/-- Exhaustion below the success cap. The permitted exchange at exhaustion
is extended (possibly also in terminals) when the cuts are released. -/
structure Exhausted (S : State σ ρ) (L : List ρ)
    (t : Mask σ) (d : Mask ρ) (budget : Nat) where
  allowed : Mask σ → Mask ρ → Prop
  baseT : Mask σ
  baseD : Mask ρ
  retainT : contains t baseT
  retainD : contains d baseD
  cheap : ∀ T D, S.tight T D → sz L D ≤ budget → allowed T D
  maximal : ∀ T D, S.tight T D → allowed T D →
    contains T baseT → contains D baseD → T = baseT


/-- D29, including the recovery case with both base supports empty. -/
theorem reset_cost {budget : Nat}
    (all : ∀ i, i ∈ L) (pos : 0 < a)
    (done : Exhausted S L t d budget)
    (next : (S.advance L t d a).tight u e) (more : active u) :
    budget < sz L (join d e) ∧ budget < sz L d + sz L e := by
  obtain ⟨ht,_,h⟩ := combined all pos next
  have cost : budget < sz L (join d e) := by
    apply Nat.lt_of_not_ge
    intro low
    have eq := done.maximal _ _ h (done.cheap _ _ h low)
      (contains_trans (join_left t u) done.retainT)
      (contains_trans (join_left d e) done.retainD)
    obtain ⟨i,hi⟩ := more
    have hx : done.baseT i = true := by rw [← eq]; simp [join,hi]
    have := ht i (done.retainT i hx)
    simp [hi] at this
  exact ⟨cost,Nat.lt_of_lt_of_le cost (sz_join_le L d e)⟩

theorem reset_unclipped {bound budget : Nat}
    (all : ∀ i, i ∈ L) (pos : 0 < a)
    (done : Exhausted S L t d (min bound budget))
    (small : L.length ≤ bound)
    (next : (S.advance L t d a).tight u e) (more : active u) :
    budget < sz L d + sz L e := by
  obtain ⟨h,k⟩ := reset_cost all pos done next more
  have h' : sz L (join d e) ≤ L.length := List.length_filter_le _ _
  omega
end LDMI.Check

