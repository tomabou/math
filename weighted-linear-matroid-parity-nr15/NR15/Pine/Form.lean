import NR15.Cedar.Match

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Pine


open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Branched.Refill NR53.Repair.Actual
open NR53.Repair.Actual.Middle NR53.Front NR15.Cedar
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l r d p : ℕ} [NeZero n]
  {x y : Tableau F} {i j : Fin n} {κ κ' : Replace.Packet F}
  {θ : Bool} {α β : Spin.Structure (Fin n)} {π q s : Fin n → ℤ}
  {P : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {Z Δ : Set (Fin n)} {I : Set ℕ} {μ : Fin n → Prop}

open NR15.Canopy NR53.Phys NR53.Phys.Roll NR53.Phys.Reader.Collect
variable {t u v b m : ℕ} {f g : Replace.Packet F} {a₀ : Entry F}
  {xs : List (Entry F)} {X Y : Refill.File F} {U : Set (Fin n)}

structure Shape (n : ℕ) (f : Replace.Packet F) : Prop where
  nested : ∀ {k l}, k ≤ l → l < f.1 → ∀ {i}, i ∈ Old.area n f k → i ∈ Old.area n f l →
    Old.area n f k ⊆ Old.area n f l
  named : ∀ k < f.1, ∃ i ∈ Old.area n f k, (f.2.1.2 k).1 = i.val

structure Shield (n : ℕ) (f : Replace.Packet F) (Z : Set (Fin n)) (t : ℕ) : Prop where
  form : Shape n f
  bound : t ≤ f.1
  sub : ∀ k < t, ∀ i ∈ Z, i ∈ Old.area n f k → Old.area n f k ⊆ Z

def Earlier (n : ℕ) (f : Replace.Packet F) (Z : Set (Fin n)) (t : ℕ) :=
  ∀ {u k l}, u ≤ t → Top n f u k → Top n f u l → k < l →
    Old.area n f k ⊆ Z → Old.area n f l ⊆ Z →
      ∃ i ∈ Old.area n f k, ∀ j ∈ Old.area n f l, j < i

def Echo (n : ℕ) (f g : Replace.Packet F) (Z : Set (Fin n)) (t u : ℕ) :=
  ∀ i ∈ Z, code f i.val t = code g i.val u

theorem Echo.symm (h : Echo n f g Z t u) : Echo n g f Z u t := fun i a => (h i a).symm

theorem fromSorted (h : Marked n f f.1) : Shape n f ∧ Earlier n f Z f.1 := by
  refine ⟨⟨fun a c _ p q => h.sorted.nested (Nat.zero_le _) a c p q,h.named⟩,?_⟩
  intro u k l u₀ a b d _ _
  exact a.larger b d ⟨fun i j c m p => h.sorted _ _ c m (p.trans_le u₀),
    fun _ c => h.named _ (c.trans_le u₀)⟩

theorem Shield.drop (h : Shield n f Z t) (a : k ≤ t) : Shield n f Z k :=
  ⟨h.form,a.trans h.bound,fun _ c => h.sub _ (c.trans_le a)⟩

theorem Shape.shield (h : Shape n f) (a : k < f.1) : Shield n f (Old.area n f k) k :=
  ⟨h,a.le,fun _ b _ c d => h.nested b.le a d c⟩

theorem Shape.locate (h : Shape n f) (p : t ≤ f.1) (a : code f i.val t = a₀::xs) :
    ∃ k, Top n f t k ∧ i ∈ Old.area n f k ∧ (f.2.1.2 k).1 = a₀.1 := by
  induction t with
  | zero => cases a
  | succ t ih =>
    by_cases b : i ∈ Old.area n f t
    · rw [at_head b] at a
      exact ⟨t,terminal ..,b,congrArg Prod.fst (List.cons.inj a).1⟩
    rw [skipped b] at a
    obtain ⟨k,w,d,q⟩ := ih (Nat.le_of_succ_le p) a
    refine ⟨_,⟨Nat.lt_succ_of_lt w.bound,?_⟩,d,q⟩
    intro l m e
    rcases (Nat.le_of_lt_succ e).eq_or_lt with rfl|e
    · exact Set.disjoint_left.mpr (fun _ hi hj => b (h.nested m.le p hi hj d))
    exact w.end_at _ m e


end NR15.Pine
