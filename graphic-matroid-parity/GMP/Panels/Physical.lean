import GMP.Panels.Selected

/-!
# Records and released sources

A legal run on a physical alternating table selects both ends of each of
its records. The regular submatrix is recovered without an assumption on
the decoder, and sources are read back by their original names.
-/

namespace GMP.Panels

open Matrix Sum Finset UMP.Shell.Chain Program

def flip {R J : Type} : V R J → V R J
  | inl p => inr (inl p)
  | inr (inl p) => inl p
  | inr (inr j) => inr (inr j)

structure Physical (R J : Type) (k : ℕ) where
  level : V R J → ℕ
  active : J → Bool
  contact : Matrix (V R J) (V R J) Bit
  pair : ∀ p, level (inl p) + level (inr (inl p)) = 2*k+2
  first : ∀ p, level (inl p) ≠ 0
  second : ∀ p, level (inr (inl p)) ≠ 0
  zero : ∀ z, level (inr (inr z)) = 0
  skew : ∀ x y, contact x y = -contact y x
  tight : Complementary (2*k+1) level contact

namespace Physical

variable {R J : Type} {k n : ℕ} {ds : List ℕ}

def board (T : Physical R J k) : PhysicalBoard (V R J) k where
  level := T.level
  mate := flip
  active := Sum.elim (fun _ => false) (Sum.elim (fun _ => false) T.active)
  contact := T.contact
  invol := by rintro (p|p|z) <;> rfl
  source := by
    rintro (p|p|z) hz
    · exact False.elim (T.first p hz)
    · exact False.elim (T.second p hz)
    · rfl
  gain := by
    rintro (p|p|z) ne
    · exact T.pair _
    · rw [Nat.add_comm]; exact T.pair _
    · exact False.elim (ne (T.zero z))
  skew := T.skew
  tight := T.tight

variable [DecidableEq R] [DecidableEq J] [Fintype R] [Fintype J]
  (T : Physical R J k) (c : Code (V R J) n ds) (ps : List (Pick n ds))

def records : Finset R := univ.filter fun p => inl p ∈ Code.selected T.board c ps

def spent : Finset J := univ.filter fun z => inr (inr z) ∈ Code.selected T.board c ps

def restriction :=
  choose (Subtype.val : ↥(T.records c ps) → R) (Subtype.val : ↥(T.spent c ps) → J)

variable {T c ps} (h : Code.Legal T.board c ps)
include h

omit [Fintype R] [Fintype J] in
theorem both (p : R) :
    inr (inl p) ∈ Code.selected T.board c ps ↔ inl p ∈ Code.selected T.board c ps :=
  h.paired (x := inl p)

def toSelected : V ↥(T.records c ps) ↥(T.spent c ps) → ↥(Code.selected T.board c ps)
  | inl p => ⟨inl p.val,(mem_filter.mp p.property).2⟩
  | inr (inl p) => ⟨inr (inl p.val),(both h p.val).mpr (mem_filter.mp p.property).2⟩
  | inr (inr z) => ⟨inr (inr z.val),(mem_filter.mp z.property).2⟩

theorem selected_value (x) : (toSelected h x).val = T.restriction c ps x := by
  rcases x with p|(p|z) <;> rfl

theorem onto : Function.Surjective (toSelected h) := by
  rintro ⟨p|(p|z),hm⟩
  · exact ⟨inl ⟨p,mem_filter.mpr ⟨mem_univ _,hm⟩⟩,rfl⟩
  · exact ⟨inr (inl ⟨p,mem_filter.mpr ⟨mem_univ _,(both h p).mp hm⟩⟩),rfl⟩
  · exact ⟨inr (inr ⟨z,mem_filter.mpr ⟨mem_univ _,hm⟩⟩),rfl⟩

theorem one : Function.Injective (toSelected h) := by
  intro x y eq
  have e := congrArg Subtype.val eq
  rw [selected_value,selected_value] at e
  rcases x with p|(p|p) <;> rcases y with q|(q|q) <;>
    simp_all [restriction,UMP.Shell.Chain.choose]

noncomputable def selection : V ↥(T.records c ps) ↥(T.spent c ps) ≃ ↥(Code.selected T.board c ps) :=
  Equiv.ofBijective (toSelected h) ⟨one h,onto h⟩


theorem regular : (T.contact.submatrix (T.restriction c ps) (T.restriction c ps)).det ≠ 0 := by
  have hz := h.contact
  rw [← det_submatrix_equiv_self (selection h),submatrix_submatrix] at hz
  have eq : (Subtype.val ∘ selection h) = T.restriction c ps :=
    funext (selected_value h)
  rw [eq] at hz
  exact hz

omit [Fintype R] in
theorem initial (z : J) (hz : z ∈ T.spent c ps) : T.active z = true :=
  h.source (x := inr (inr z)) (mem_filter.mp hz).2 (T.zero z)

theorem sources : (T.spent c ps).card = 2*ps.length := by
  have count := h.layer 0 (Nat.zero_le _)
  rw [← Equiv.sum_comp (selection h)] at count
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at count
  change (∑ p : ↥(T.records c ps), if T.level (inl p.val) = 0 then 1 else 0) +
    ((∑ p : ↥(T.records c ps), if T.level (inr (inl p.val)) = 0 then 1 else 0) +
    ∑ z : ↥(T.spent c ps), if T.level (inr (inr z.val)) = 0 then 1 else 0) = _ at count
  simp [T.first,T.second,T.zero] at count
  exact count

theorem volume : (T.records c ps).card = ps.length * (2*k+1) := by
  have count := Fintype.card_congr (selection h)
  simp only [V,Fintype.card_sum,Fintype.card_coe,sources h,h.count] at count
  nlinarith

end Physical
end GMP.Panels
