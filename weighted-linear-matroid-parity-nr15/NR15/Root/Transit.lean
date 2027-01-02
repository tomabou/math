import NR15.Root.Half

/-! Connect a DP terminal and its transit columns to a principal test
on the underlying alternating space. Both tests and transit positions
may use arbitrary response vectors. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Transit
open DP NR53 NR53.Skew Matrix Finset
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
  {K : Matrix I I F} {P V R : Finset ℕ} {A : Columns F} {a b : Col F}
  {o u : ℕ → I → F} {t : Bool → I → F}

abbrev Probes (P V : Finset ℕ) := ↥(P ∩ V : Finset ℕ) ⊕ Bool
abbrev Used (P V : Finset ℕ) := ↥P ⊕ Probes P V

def incoming {Y : Type} (P V : Finset ℕ) (u : ℕ → Y) (t : Bool → Y) :
    Probes P V → Y := Sum.elim (fun j => u j.val) t

def chosen {Y : Type} (P V : Finset ℕ) (o u : ℕ → Y) (t : Bool → Y) :
    Used P V → Y := Sum.elim (fun j => o j.val) (incoming P V u t)

def contact (K : Matrix I I F) (x y : I → F) := x ⬝ᵥ K *ᵥ y

def gram (P V : Finset ℕ) (K : Matrix I I F)
    (o u : ℕ → I → F) (t : Bool → I → F) :=
  let M := Matrix.of (fun i j => chosen P V o u t j i)
  Mᵀ * K * M

theorem entry (i j : Used P V) :
    gram P V K o u t i j = contact K (chosen P V o u t i) (chosen P V o u t j) := by
  rw [gram,Matrix.mul_assoc]
  rfl

structure Models (R V : Finset ℕ) (K : Matrix I I F) (o u : ℕ → I → F)
    (t : Bool → I → F) (A : Columns F) (a b : Col F) : Prop where
  alt : Alt K
  transit : ∀ i ∈ R, ∀ j ∈ R ∩ V, contact K (o i) (u j) = A j i
  top : ∀ i ∈ R, contact K (o i) (t true) = a i
  bottom : ∀ i ∈ R, contact K (o i) (t false) = b i
  zero : ∀ i j, contact K (incoming R V u t i) (incoming R V u t j) = 0

theorem Models.zero_sub (h : Models R V K o u t A a b) (s : P ⊆ R)
    (i j : Probes P V) :
    contact K (incoming P V u t i) (incoming P V u t j) = 0 := by
  let f : Probes P V → Probes R V :=
    Sum.map (fun j => ⟨j.val,inter_subset_inter_right s j.property⟩) id
  have e (k : Probes P V) : incoming P V u t k = incoming R V u t (f k) := by
    cases k <;> rfl
  rw [e,e j,h.zero]

theorem Models.cross (h : Models R V K o u t A a b) (s : P ⊆ R) :
    (gram P V K o u t).submatrix Sum.inr Sum.inl = -DP.grid P V A a b := by
  ext j i
  rw [submatrix_apply,entry,contact,h.alt.skew,Matrix.neg_apply]
  congr 1
  cases j with
  | inl j => exact h.transit i.val (s i.property) j.val (inter_subset_inter_right s j.property)
  | inr d =>
    cases d
    · exact h.bottom i.val (s i.property)
    · exact h.top i.val (s i.property)

theorem Models.test (h : Models R V K o u t A a b) (s : P ⊆ R) :
    Pair V A a b P ↔ (P \ V).card = 2 ∧ Regular (gram P V K o u t) := by
  have z (i j : Probes P V) : gram P V K o u t (.inr i) (.inr j) = 0 := by
    rw [entry]
    exact h.zero_sub s i j
  rw [Half.grid_iff]
  refine and_congr_right fun c => ?_
  have d : Fintype.card ↥P = Fintype.card (Probes P V) := by
    dsimp only [Probes]
    rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_bool,Fintype.card_coe,
      ← c,card_inter_add_card_sdiff]
  have alt : Alt (gram P V K o u t) := h.alt.congruence _
  rw [Half.regular d alt z,h.cross s]
  simp only [Half.Inject,neg_mulVec,neg_eq_zero]

theorem Models.best (h : Models R V K o u t A a b) (z : Best R (Pair V A a b) P) :
    Best R (fun Q => (Q \ V).card = 2 ∧ Regular (gram Q V K o u t)) P :=
  z.transfer (fun _ sub => h.test sub)

theorem Models.none (h : Models R V K o u t A a b)
    (z : ¬∃ P ⊆ R, Pair V A a b P) (s : P ⊆ R) (c : (P \ V).card = 2) :
    ¬ Regular (gram P V K o u t) :=
  fun w => z ⟨_,s,(h.test s).mpr ⟨c,w⟩⟩

end NR15.Root.Transit
