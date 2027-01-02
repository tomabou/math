import NR15.Root.MdFinish
import NR53.WideLabLedgerOrient

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
local notation "Iso" => (I → F) ≃ₗ[F] (I → F)
variable {p s q t : I → ℤ} {L : Set I} {a b i j k : I}
  {w d l : ℤ} {x y : Ext F (I → F)}
  {B G C H : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {A Z : Form F (I → F)}
  {v : I → F} {P : FamilyOut F I}
variable {X Y : List I} {E T R U : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {h : v a = 1}
  {δ : I → F}
variable {ρ ρ' φ : I → I} {α β : Upper I} {r : Bool} {π σ π' σ' p' s' u t' : I → ℤ}
  {J Ω Ω' : Set I} {γ ξ γ' ξ' : ℤ} {Z₀ Z₁ : List I}
  {A₀ A₁ C₀ C₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {Q P' Q' : FamilyOut F I}
variable {Δ Δ' : Set I} {z z' : Ext F (I → F)} {K : Form F (I → F)}
open Wedge.Recover
variable {V₀ R₀ : Type} [Fintype V₀] [DecidableEq V₀] [DecidableEq R₀]
  {τ : I → R₀ → Prop} {Θ : V₀ → Tagged F I R₀} {j₀ : V₀}
  {S₀ S₁ : Set V₀} {J₀ J₁ : Finset R₀}

structure Surface (τ : I → R₀ → Prop) (Θ : V₀ → Tagged F I R₀) (S₀ : Set V₀)
    (α : Upper I) (ρ : I → I) (Ω : Set I) (π σ p s : I → ℤ) (γ ξ : ℤ)
    (Q : FamilyOut F I) (A₀ A₁ : D ≃ₗ[F] D) : Prop where
  semantics : Ready α ρ Ω π σ p s γ ξ Q A₁
  selected : Panel τ Θ S₀ α ρ Ω π σ p s γ ξ Q A₀ A₁



theorem Surface.ground (u : Upper.Build r α ρ π p s P B) (o : ∀ i, s i % 2 = 1) :
    Surface τ Θ ∅ α ρ ∅ π s p s 0 0 P B B :=
  ⟨Ready.ground u o,Panel.ground u o⟩

theorem Surface.adjust (h : Surface τ Θ S₀ α ρ Ω π σ p s γ ξ P B G)
    (o : ∀ i, σ i % 2 = 1) (u : ∀ i, s i % 2 = 1)
    (v : ∀ i ∈ α.zone, π i = π' i ∧ σ i = σ' i ∧ p i = p' i ∧ s i = s' i) :
    Surface τ Θ S₀ α ρ Ω π' σ' p' s' γ ξ P B G :=
  ⟨h.semantics.adjust o u v,h.selected.adjust o u v⟩

theorem Surface.join {C C' : D ≃ₗ[F] D}
    (h : Surface τ Θ S₀ α ρ Ω π σ p s γ ξ P B G)
    (k : Surface τ Θ S₁ β ρ Ω' π σ p s γ' ξ' P' C C')
    (d : Disjoint S₀ S₁) (f : Disjoint α.zone β.zone)
    (o : ∀ i, σ i % 2 = 1) (u : ∀ i, s i % 2 = 1) :
    Surface τ Θ (S₀ ∪ S₁) (.merge α β) ρ (Ω ∪ Ω') π σ p s (γ+γ') (ξ+ξ')
      (combine P P') (B.trans C) (G.trans C') :=
  ⟨h.semantics.join k.semantics f o u,h.selected.join k.selected d f o u⟩

theorem Surface.high {k : v a = 1}
    (h : Surface τ Θ S₀ α ρ Ω π σ p s γ ξ P B G)
    (o : ∀ i, σ i % 2 = 1) (u : ∀ i, s i % 2 = 1)
    (y : 0 < l) (mem : a ∈ α.zone) (g : Legal p s A) (t : Allowed p s a v)
    (away : Confined (liftAt A a v k) α.zone)
    (q : Realizes (stretch p a l) s (installed P p A a v) (stars F a α.zone)) :
    Surface τ Θ S₀ (.rise l α) ρ Ω π σ (stretch p a l) s γ ξ
      (installed P p A a v) (B.trans (liftAt A a v k)) (G.trans (liftAt A a v k)) :=
  ⟨h.semantics.raise o u y mem g t away q,h.selected.high o u y mem g t away q⟩

end NR53.Wedge.Spin.Deferred.Nested

/-! Synchronous storage of a second frontier. During a period the real-axis
names stay fixed. Previous virtual leaves all occur strictly inside this one. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew
open Wedge.Recover Ledger
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {n : ℕ}
variable {r₀ : Bool} {g : V}
  {B : Base V n} {D : V → Act F n} {θ ρ : (Fin n) → (Fin n)} {π₀ π χ τ π₁ χ₂ p₂ s₂ : (Fin n) → ℤ}
  {l : ℤ} {j₀ i₀ : (Fin n)} {H : Form F ((Fin n) → F)}
  {Γ : V → Upper (Fin n)} {U : V → (Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))} {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F ((Fin n) → F) ≃ₗ[F] Ext F ((Fin n) → F)}


structure Storage (B : Base V n) (D : V → Act F n) (θ : (Fin n) → (Fin n)) (π₀ : (Fin n) → ℤ)
    (Γ : V → Upper (Fin n)) (U : V → (Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))) (P : V → Tagged F (Fin n) (Fin n)) : Prop where
  odd : ∀ i, B.side i % 2 = 1
  path : Lineage B D
  zone : ∀ g, (Γ g).zone = B.area g
  hue : ∀ g, (Γ g).uniform B.side
  fixedFunction : ∀ g, Confined (U g) (B.area g)
  loaded : ∀ g l, 0 < l →
    Surface Eq P {g} (.rise l (Γ g)) θ (Γ g).zone π₀ B.side
      (stretch (edge (B.axis g) (D g).pin (B.price g)) (D g).pin l)
      (edge (B.axis g) (D g).pin B.side) (Ledger.amounts B D g) (Ledger.weights B D g)
      (leaf F (stretch (edge (B.axis g) (D g).pin (B.price g)) (D g).pin l)
        (edge (B.axis g) (D g).pin B.side) (D g).pin (Γ g).zone)
      (LinearEquiv.refl F _) ((U g).trans ((D g).op (B.axis g)))

namespace Storage
variable (z : Storage B D θ π₀ Γ U P)
include z

theorem sep {i j : V} (h : i ≠ j) : Disjoint (Γ i).zone (Γ j).zone := by
  rw [z.zone,z.zone]
  exact Set.disjoint_left.mpr fun _ a c => Set.disjoint_left.mp (B.apart i j h) a c

theorem effect (g : V) :
    WithinAxes ((U g).trans ((D g).op (B.axis g))) (B.area g) ∧
      Remote ((U g).trans ((D g).op (B.axis g))) (B.area g) := by
  have k := z.fixedFunction g
  have w := (z.path g).proper.held
  exact ⟨k.inside.chain w.stays,k.remote.chain w.remote⟩

theorem pass {S : Set (Fin n)} (g : V) (sep : Disjoint (B.area g) S)
    (a : WithinAxes A₀ S) (b : Remote A₀ S) (x) :
    A₀ (((U g).trans ((D g).op (B.axis g))) x) =
      ((U g).trans ((D g).op (B.axis g))) (A₀ x) := by
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,
    (z.path g).commutes sep a b,(z.fixedFunction g).commute sep a b]

theorem pass_all {S : Set (Fin n)}
    (sep : ∀ g ∈ l₀, Disjoint (B.area g) S)
    (a : WithinAxes A₀ S) (b : Remote A₀ S) (x) :
    A₀ (Ledger.chain B U D l₀ x) = Ledger.chain B U D l₀ (A₀ x) := by
  induction l₀ generalizing x with
  | nil => rfl
  | cons g l ih =>
    rw [Ledger.chain,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
      ih (fun k m => sep k (List.mem_cons_of_mem _ m))]
    exact congrArg (Ledger.chain B U D l)
      (z.pass g (sep g (List.mem_cons_self ..)) a b x)

end Storage

theorem Storage.order (z : Storage B D θ π₀ Γ U P)
    (p : l₀.Perm l₁) :
    Ledger.chain B U D l₀ = Ledger.chain B U D l₁ := by
  induction p with
  | nil => rfl
  | cons g _ ih => rw [Ledger.chain,Ledger.chain,ih]
  | swap i j l =>
    by_cases h : j = i
    · subst j;rfl
    have u := z.sep h
    rw [z.zone,z.zone] at u
    apply LinearEquiv.ext
    intro x
    exact congrArg (Ledger.chain B U D l)
      (z.pass j u (z.effect i).1 (z.effect i).2 x)
  | trans _ _ a b => exact a.trans b

theorem Storage.reorder (z : Storage B D θ π₀ Γ U P)
    (a : l₀.Nodup) (b : l₁.Nodup) (c : ∀ g, g ∈ l₀ ↔ g ∈ l₁) :
    Ledger.chain B U D l₀ = Ledger.chain B U D l₁ :=
  z.order ((List.perm_ext_iff_of_nodup a b).mpr c)

inductive Fills (Γ : V → Upper (Fin n)) :
    Upper (Fin n) → Upper (Fin n) → Finset V → Prop
  | real (a : Spin.Structure (Fin n)) : Fills Γ (.real a) (.real a) ∅
  | cut {l : ℤ} {β : Spin.Structure (Fin n)} {g : V} (eq : β.zone = (Γ g).zone) :
      Fills Γ (.cut l β) (.rise l (Γ g)) {g}
  | merge {c d : Upper (Fin n)} {α β : Upper (Fin n)} {S T : Finset V}
      (one : Fills Γ c α S) (two : Fills Γ d β T) (sep : Disjoint S T) :
      Fills Γ (.merge c d) (.merge α β) (S ∪ T)
  | rise {l : ℤ} {c : Upper (Fin n)} {α : Upper (Fin n)} {S : Finset V}
      (child : Fills Γ c α S) : Fills Γ (.rise l c) (.rise l α) S

theorem Fills.zone (u : Fills Γ c d S₀) : c.zone = d.zone := by
  induction u with
  | real => rfl
  | cut h => exact h
  | merge _ _ _ a b => exact congrArg₂ (· ∪ ·) a b
  | rise _ h => exact h

theorem Fills.subset (u : Fills Γ c d S₀) (h : g ∈ S₀) : (Γ g).zone ⊆ c.hidden := by
  induction u with
  | real => simp at h
  | cut q =>
    obtain rfl := Finset.mem_singleton.mp h
    exact q.symm.subset
  | merge _ _ _ a b =>
    exact Or.elim (Finset.mem_union.mp h)
      (fun m => Set.Subset.trans (a m) Set.subset_union_left)
      (fun m => Set.Subset.trans (b m) Set.subset_union_right)
  | rise _ a => exact a h

theorem Fills.complete (u : Fills Γ c d S₀) (v : i₀ ∈ c.hidden) :
    ∃ g ∈ S₀, i₀ ∈ (Γ g).zone := by
  induction u with
  | real => exact False.elim v
  | @cut l β g q =>
    exact ⟨g,mem_singleton_self _,q ▸ (show i₀ ∈ β.zone from v)⟩
  | merge _ _ _ a b =>
    rcases v with v|v
    · obtain ⟨g,m,w⟩ := a v
      exact ⟨g,mem_union_left _ m,w⟩
    obtain ⟨g,m,w⟩ := b v
    exact ⟨g,mem_union_right _ m,w⟩
  | rise _ a => exact a v

theorem Fills.all (u : Fills Γ c d S₀)
    (z : Storage B D θ π₀ Γ U P)
    (h : Synced (.refl _) B D c ρ π χ) : S₀ = univ := by
  apply Finset.eq_univ_of_forall
  intro g
  have v : B.axis g ∈ B.area g := B.mem g
  obtain ⟨b,m,t⟩ := u.complete ((h.hidden _).mpr ⟨g,v⟩)
  rw [z.zone] at t
  exact B.eq t v ▸ m
theorem Fills.disjoint (u : Fills Γ c d S₀) (v : Fills Γ a₁ a₂ S₁)
    (z : Storage B D θ π₀ Γ U P)
    (sep : Disjoint c.zone a₁.zone) : Disjoint S₀ S₁ := by
  apply Finset.disjoint_left.mpr
  intro g a b
  have t : B.axis g ∈ (Γ g).zone := by
    rw [z.zone]
    exact B.mem g
  exact Set.disjoint_left.mp sep (c.hidden_subset (u.subset a t))
    (a₁.hidden_subset (v.subset b t))

theorem Storage.factor (z : Storage B D θ π₀ Γ U P)
    (h : Fills Γ a₁ a₂ S₁) (v : l₁.toFinset = S₁)
    (sep : Disjoint c.zone a₁.zone) (f : Confined A₀ c.zone)
    (l₀ : List V) (A₁ : (Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))) :
    (Ledger.chain B U D (l₀++l₁)).trans (A₀.trans A₁) =
      ((Ledger.chain B U D l₀).trans A₀).trans ((Ledger.chain B U D l₁).trans A₁) := by
  rw [Ledger.chain_append]
  apply LinearEquiv.ext
  intro x
  simp only [LinearEquiv.trans_apply]
  apply congrArg A₁
  refine z.pass_all ?_ f.inside f.remote _
  intro g m
  rw [← z.zone]
  exact sep.symm.mono_left ((h.subset (v ▸ List.mem_toFinset.mpr m)).trans a₁.hidden_subset)


end NR53.Wedge.Spin.Deferred.Nested
