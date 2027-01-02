import NR15.Root.MdDivider
import NR15.Root.MdHold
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

theorem confined (s : Silent (orderTag n κ) θ π σ trees start₀ time cards o c₀ sel T E)
    (h : Freeze trees time cards π π₁ ρ) (odd : ∀ i, σ i % 2 = 1) :
    band (fun g => (trees g).zone) (Spin.physical (form E)) = Spin.physical (form E) := by
  apply total_band
  induction s with
  | void =>
    intro i j v
    exact ((localized (confined_id _ ∅) i j v).1).elim
  | chosen g u =>
    intro i j v
    exact ⟨g,localized u.kept.clean.build.confined i j v⟩
  | merge l r _ sep x y =>
    have b := (l.kept h odd).clean.build
    rw [joint_form b.operator b.confined (r.kept h odd).clean.build.confined sep]
    intro i j v
    rw [Matrix.add_apply] at v
    by_contra z
    exact v (by rw [not_ne_iff.mp (mt (x i j) z),
      not_ne_iff.mp (mt (y i j) z),add_zero])

theorem belongs (s : Silent (orderTag n κ) θ π σ trees start₀ time cards o c₀ sel T E)
    (u : o ≤ t) (v : t < o+c₀.nodes) :
    ∃ g ∈ sel, zone t ⊆ (trees g).zone := by
  induction s with
  | void => simp [Upper.nodes,Structure.nodes] at v;omega
  | chosen g e =>
    exact ⟨g,mem_singleton_self _,fun i h => e.kept.taped.span.inside t u v i h⟩
  | @merge o c d S T P Q G H l r _ _ x y =>
    rw [Upper.nodes,← Nat.add_assoc] at v
    by_cases p : t < o+c.nodes
    · obtain ⟨g,a,b⟩ := x u p
      exact ⟨g,mem_union_left _ a,b⟩
    obtain ⟨g,a,b⟩ := y (Nat.le_of_not_gt p) v
    exact ⟨g,mem_union_right _ a,b⟩

theorem addressed (s : Silent (orderTag n κ) θ π σ trees start₀ time cards 0 c₀ sel T E)
    (l : κ.1 = c₀.nodes)
    (nodes : ∀ g, (trees g).zone = B₀.area g)
    (r : Raw n χ κ D p₀) (pick : ℕ → Prop) :
    FixedOn B₀.area (chain (Reel.step n κ) pick κ.1) ∧
      FixedOn B₀.area (chain (Reel.step n κ) pick κ.1)⁻¹ := by
  refine under r (fun t w _ g => ?_) le_rfl
  obtain ⟨f,_,p⟩ := belongs s (Nat.zero_le t) (by omega)
  rw [nodes] at p
  by_cases e : f = g
  · subst f; exact Or.inl p
  exact Or.inr ((B₀.apart f g e).mono_left p)

theorem internal (sync : Synced (.refl _) B₀ Ξ c₀ θ π σ)
    (sep : c₀.Separate) :
    included B₀.area i j ↔ c₀.internal i j := by
  constructor
  · rintro ⟨g,x,y⟩
    obtain ⟨_,_,a,b⟩ := sync.hit g
    exact (a.inside sep ((b.zone i).mp x)).mpr ((b.zone j).mp y)
  intro h
  obtain ⟨g,x⟩ := sync.all i ((Pivot.hidden h).1)
  obtain ⟨_,_,a,b⟩ := sync.hit g
  exact ⟨g,x,(b.zone j).mpr ((a.inside sep ((b.zone i).mp x)).mp h)⟩

theorem zero_current (sync : Synced (.refl _) B₀ Ξ c₀ θ π σ)
    (v : Upper.Clean r₀ c₀ θ π P σ T E)
    (w : ∀ i j, c₀.full.together i j → M.val (axis F i) (axis F j) = 0) :
    band B₀.area (Spin.physical (forestForm M E)) = 0 :=
  zero_band fun g _ x _ y =>
    v.off ((internal sync v.build.separate).mp ⟨g,x,y⟩) w

theorem difference (s : Silent (orderTag n κ) θ π σ trees start₀ time cards 0 c₀ sel T E)
    (h : Freeze trees time cards π π₁ ρ) (odd : ∀ i, σ i % 2 = 1)
    (l : κ.1 = c₀.nodes)
    (nodes : ∀ g, (trees g).zone = B₀.area g)
    (r : Raw n χ κ D p₀)
    (u : Spin E₁) (v : E₁ 1 = 1)
    (z : band B₀.area (Spin.physical (forestForm M E₁)) = 0) :
    between B₀.area (Spin.physical (forestForm M (E.trans E₁))) =
      Repair.transport (full₀) (Spin.physical (forestForm M E₁)) := by
  have b := (s.kept h odd).taped
  have k := confined s h odd
  simp_rw [nodes] at k
  refine outside (addressed s l nodes r _).1 k z ?_
  rw [forest_chain _ _ u v,realized _ b.built.operator b.built.confined.one,
    NR15.Flag.Glass.basis_eq b l,Sparse.dual_shift]


end NR15.Root.Carve
