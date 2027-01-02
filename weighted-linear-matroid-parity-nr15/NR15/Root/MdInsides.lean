import NR15.Root.MdGrade
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Carve
open NR15.Root.Slice
open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u v r z x y : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

open NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
variable {I : Type} {L : I → Set (Fin n)} {X : Set (Fin n)} {g : I}
   {χ : Fin n → Bool} {pick : ℕ → Prop} {b₀ : Mem Bool}
   {C P₀ X₀ : Matrix (Fin n) (Fin n) F}
   {E₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
   {c₀ d₀ : Upper (Fin n)} {ρ : Fin n → Fin n}
   {M M₀ : Form F (Fin n → F)}
local notation "zone" => Old.area n κ
local notation "point₀" => Old.pin n κ
local notation "full₀" => chain (Reel.step n κ) (fun _ => True) (Prod.fst κ)

open NR53.Repair.Actual.Retie NR53.Wedge.Spin.Deferred.Ledger
variable [Fintype I] [DecidableEq I]
   {B₀ : Base I n} {Ξ : I → Act F n}
   {trees : I → Upper (Fin n)} {start₀ : I → ℕ} {time : I → ℤ} {cards : I → Ticket F n}
   {o : ℕ} {sel : Finset I} {θ : Fin n → Fin n} {π₁ : Fin n → ℤ}
   {K₀ : Replace.Packet F}

open NR15.Root.Tidy NR53.Wedge.Spin.Deferred.Nested.Cut Cut.Lens
variable {warm cold : Mem Bool}
    {M₁ : ℕ} {D₁ : Postorder.Split.Table} {p₁ : Mem ℕ}
local notation "idx" => NR53.Wedge.Spin.Deferred.Nested.Cut.Lens.rank
local notation "little" => fun k => ¬ heavy n κ b₀ (sort N H a) k
local notation "cold₀" => clip n κ cold
local notation "warm₀" => clip n κ warm
local notation "χ₀" => fun i : Fin n => b₀ (Fin.val i)



def nilForm (F : Type) [Field F] (n : ℕ) : Form F (Fin n → F) :=
  ⟨0,fun _ => rfl⟩

theorem prior (u : Spin E) (q : E 1 = 1) :
    Spin.physical (forestForm (nilForm F n) E) = Spin.physical (form E) := by
  have z : Spin.physical (nilForm F n) = 0 := rfl
  rw [realized _ u q,z]
  simp [Repair.transport]

theorem inner (s : Silent (orderTag n κ) θ π σ trees start₀ time cards 0 c₀ sel T E)
    (h : Freeze trees time cards π π₁ ρ) (odd : ∀ i, σ i % 2 = 1)
    (l : κ.1 = c₀.nodes)
    (nodes : ∀ g, (trees g).zone = B₀.area g)
    (r : Raw n χ κ D p₀)
    (u : Spin E₁) (v : E₁ 1 = 1)
    (z : band B₀.area (Spin.physical (forestForm M E₁)) = 0) :
    band B₀.area (Spin.physical (forestForm M (E.trans E₁))) =
      Spin.physical (forestForm (nilForm F n) E) := by
  have y := difference s h odd l nodes r u v z
  have b := (s.kept h odd).taped
  unfold between at y
  rw [prior b.built.operator b.built.confined.one]
  rw [sub_eq_iff_eq_add] at y
  apply add_left_cancel (a := Repair.transport (full₀) (Spin.physical (forestForm M E₁)))
  rw [← y,forest_chain _ _ u v,realized _ b.built.operator b.built.confined.one,
    NR15.Flag.Glass.basis_eq b l,Sparse.dual_shift,add_comm]

theorem inner_low (z : Raw n χ κ D p₀)
    (f : ∀ k < (cold₀).1, Old.area n (cold₀) k ⊆ X)
    (cw : FixedOn L (passing n (cold₀) b₀ N H a)⁻¹)
    (p : ∀ k < κ.1, cold k = true ↔ warm k ≠ true)
    (v : ∀ k < (warm₀).1, ¬ heavy n (warm₀) b₀ (sort N H a) k →
      Old.area n (warm₀) k ⊆ Xᶜ)
    (dc : ∀ g, L g ⊆ X) (K : Matrix (Fin n) (Fin n) F) :
    band L (lowTable κ b₀ N H a K) = lowTable (cold₀) b₀ N H a (band L K) := by
  have cut := clearing z p (fun t h => or_iff_not_imp_right.mpr
    (fun a => f _ (saved_at h (not_not.mp a)).1)) v
  have va : Forest.Block Xᶜ (passing n (warm₀) b₀ N H a)⁻¹ := by
    unfold passing
    change Forest.Block Xᶜ (chain _ _ (idx warm κ.1))⁻¹
    rw [clipped _ le_rfl]
    refine (Thin.supported z (fun t h p => ?_) le_rfl).2
    have b := v _ (saved_at h p.1).1 (fun r => p.2 ((bound_eq _ h p.1).mp r))
    rwa [zone_exact h p.1] at b
  change band L (Repair.transport (passing n κ b₀ N H a)⁻¹ K) = _
  rw [cut,Matrix.mul_inv_rev,← transport_comp,cw.commutes,
    away va (fun t => disjoint_compl_left.mono_right (dc t))]
  rfl

theorem band_grade (v : Graded K χ Bool.not) : Graded (band L K) χ Bool.not := by
  intro i j h
  rw [band, Matrix.of_apply] at h
  split at h
  · exact v i j h
  exact False.elim (h rfl)

variable {a₀ : Fin n → Fin n}
def locked (X : Set (Fin n)) (r : Fin n → Fin n) (i : Fin n) :=
  if i ∈ X then r i else i

theorem same_class {α : Spin.Structure (Fin n)} (s : α.Pairs (localName a₀))
    (i : Fin n) (h : i ∈ α.zone) (j : Fin n) (e : a₀ j = a₀ i) : j ∈ α.zone := by
  induction α with
  | void => exact h.elim
  | pair a b =>
    obtain ⟨t,w,u⟩ := s
    have x : a₀ i = a := by rcases h with (rfl|rfl);exact t;exact w
    exact u j (e.trans x)
  | merge _ _ u v =>
    exact (show _ ∨ _ from h).imp (u s.1) (v s.2)
  | stretchBy _ _ u => exact u s h

theorem part (s : Refill.Labels a₀ θ c₀)
    (i : Fin n) (h : i ∈ c₀.zone) (j : Fin n) (e : a₀ j = a₀ i) : j ∈ c₀.zone := by
  induction c₀ with
  | real => exact same_class s i h j e
  | cut => exact ((s i h).2 j).mpr e
  | merge _ _ u v => exact (show _ ∨ _ from h).imp (u s.1) (v s.2)
  | rise _ _ u => exact u s h

theorem fixed_name (h : ∀ i, a₀ (a₀ i) = a₀ i) :
    ∀ i, locked X a₀ (locked X a₀ i) = locked X a₀ i := by
  intro i
  unfold locked
  split <;> simp_all

theorem cut_labels (s : Refill.Labels a₀ θ c₀) (sub : c₀.zone ⊆ X)
    (closed : ∀ i ∈ X, ∀ k, a₀ k = a₀ i → k ∈ X)
    (h : ∀ i, a₀ (a₀ i) = a₀ i) :
    Refill.Labels (locked X a₀) θ c₀ := by
  have t (i : Fin n) (w : i ∈ X) (k : Fin n) :
      locked X a₀ k = a₀ i ↔ a₀ k = a₀ i := by
    by_cases y : k ∈ X
    · simp [locked,y]
    rw [locked,ite_eq_right y]
    exact iff_of_false (fun e => y (e.symm ▸ closed i w _ (h i)))
      (fun e => y (closed i w k e))
  induction c₀ with
  | real α =>
    refine retained_names s (fun i a k => ?_)
    by_cases y : k ∈ X
    · simp [locked,y]
    rw [locked,ite_eq_right y]
    exact iff_of_false (fun e => y (e.symm ▸ sub a)) (fun p => by
      have r := h k;rw [p] at r
      exact y (closed i (sub a) _ (p.trans r.symm)))
  | cut _ _ =>
    intro j hj
    have u := sub hj
    refine ⟨(ite_eq_left u).trans (s j hj).1,fun k => ?_⟩
    rw [(s j hj).2 k,show locked X a₀ j = a₀ j from ite_eq_left u,t j u]
  | merge _ _ a b => exact ⟨a s.1 (Set.subset_union_left.trans sub),
      b s.2 (Set.subset_union_right.trans sub)⟩
  | rise _ _ a => exact a s sub

end NR15.Root.Carve
