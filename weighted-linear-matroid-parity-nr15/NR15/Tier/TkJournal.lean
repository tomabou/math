import NR15.Tier.TjJournal
import NR53.InitLabPeriodNormalize
import NR15.Root.MdPressed

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Phys.Roll Spin.Deferred
open scoped Classical
namespace Release

variable {F : Type} [Field F] [DecidableEq F] {n : ℕ}
  {p s π : Fin n → ℤ} {h : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F}
  {u v : Fin n → Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {d : Plate F n} {P Q : FamilyOut F (Fin n)} {t : ℕ}
  {α β : Spin.Structure (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {K : Form F (Fin n → F)} {z : Roll.Layer F} {S : Set (Fin n)}
  {T : Fin n → FamilyOut F (Fin n)} {b₀ b₁ b₂ : Replace.Packet F} {e : ℕ}
  {X : Set (Fin n)} {γ : Upper (Fin n)}

variable {m : Menu n}

open Branched.Rescan.Period

variable [NeZero n] {x : Cabinet F} {V : Grid F} {τ : Account n}
  {J : Matrix (Fin n) (Fin n) F}
  {H U : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {Y : H → FamilyOut F (Fin n)} {W : Set H}

open Spin.Fold Spin.Deferred.Mixed Spin.Deferred.Nested Branched
variable {r μ : Fin n → Fin n} {xs : List (Slip F (Fin n))} {ζ : Upper (Fin n)}

open Actual.Gauge Reduce.Peel
variable {R₀ : Reduce.Peel.State F} {fees : Mem ℤ} {κ : Replace.Packet F}

variable {l m₀ : ℤ}

theorem sites_iff {f : ℤ → Spin.Structure (Fin n) → Prop} :
    Tests (fun _ _ => True) f γ ↔ ∀ l α, γ.Site l α → f l α := by
  induction γ with
  | real a => exact iff_of_true (all_trivial a) (fun _ _ h => False.elim h)
  | cut l a =>
    exact ⟨fun z _ _ h => by obtain ⟨rfl,rfl⟩ := h; exact z,fun h => h l a ⟨rfl,rfl⟩⟩
  | merge _ _ a b =>
    rw [Tests,a,b]
    exact ⟨fun h _ _ t => Or.elim t (h.1 _ _) (h.2 _ _),fun h =>
      ⟨fun _ _ t => h _ _ (.inl t),fun _ _ t => h _ _ (.inr t)⟩⟩
  | rise _ _ a => exact a

theorem sites_back (h : Mixed.Across γ ζ) (x : ζ.Site l α) : γ.Site l α :=
  (sites_iff (γ:=ζ) (f:=fun l α => γ.Site l α)).mp
    (h.labels _ _ (sites_iff.mpr (fun _ _ a => a))) _ _ x

theorem hidden_site (h : i ∈ γ.hidden) : ∃ l β, γ.Site l β ∧ i ∈ β.zone := by
  induction γ with
  | real => exact False.elim h
  | cut l β => exact ⟨l,β,⟨rfl,rfl⟩,h⟩
  | merge _ _ u v =>
    rcases h with t|t
    · obtain ⟨l,β,e,b⟩ := u t
      exact ⟨l,β,.inl e,b⟩
    obtain ⟨l,β,e,b⟩ := v t
    exact ⟨l,β,.inr e,b⟩
  | rise _ _ u => exact u h

theorem unique_site (d : γ.Separate) (x : γ.Site l α) (y : γ.Site m₀ β)
    (u : i ∈ α.zone) (v : i ∈ β.zone) : l = m₀ ∧ α = β := by
  induction γ with
  | real => exact False.elim x
  | cut => exact ⟨x.1.symm.trans y.1,x.2.symm.trans y.2⟩
  | merge _ _ a b =>
    rcases x with x|x <;> rcases y with y|y
    · exact a d.1 x y
    · exact (Set.disjoint_left.mp d.2.2 (x.zone u) (y.zone v)).elim
    · exact (Set.disjoint_left.mp d.2.2 (y.zone v) (x.zone u)).elim
    exact b d.2.1 x y
  | rise _ _ a => exact a d x y

theorem sites_eq (h : Mixed.Across γ ζ) (d : γ.Separate) (e : Spacious γ) :
    ζ.Site l α ↔ γ.Site l α := by
  refine ⟨sites_back h,fun x => ?_⟩
  have large := (sites_iff (γ:=γ) (f:=fun _ α => ∀ i j, ¬α.zone ⊆ {i,j})).mp e _ _ x
  obtain ⟨i,u⟩ : α.zone.Nonempty :=
    Classical.byContradiction fun k => large 0 0 (fun _ z => (k ⟨_,z⟩).elim)
  obtain ⟨l',β,y,v⟩ := hidden_site (γ:=ζ) (i:=i) (by rw [h.hidden];exact x.below u)
  obtain ⟨rfl,rfl⟩ := unique_site d x (sites_back h y) u v
  exact y

/-- Only the exposed support participates in owner selection.
An axis outside this support is its own owner. -/
def effective (X : Set (Fin n)) (root : Fin n → Fin n) (i : Fin n) :=
  if i ∈ X then root i else i

theorem effective_at (h : i ∈ X) : effective X root i = root i := ite_eq_left h

theorem effective_fixed (h : ∀ i, root (root i) = root i) :
    ∀ i, effective X root (effective X root i) = effective X root i := by
  intro i
  unfold effective
  split <;> simp_all

theorem effective_part (h : j ∈ X) (e : ∀ i ∈ X, ∀ k, root k = root i → k ∈ X)
    (x : root j = j) : effective X root i = j ↔ root i = j := by
  unfold effective
  split
  · exact Iff.rfl
  rename_i g
  exact iff_of_false (fun y => g (y.symm ▸ h)) (fun t => g (e _ h i (t.trans x.symm)))

theorem effective_labels (h : Refill.Labels root root γ) (sub : γ.zone ⊆ X)
    (e : ∀ i ∈ X, ∀ k, root k = root i → k ∈ X) (g : ∀ i, root (root i) = root i) : Refill.Labels (effective X root) root γ := by
  induction γ with
  | real a =>
    change a.Pairs _ at h ⊢
    induction a with
    | void => trivial
    | pair j i =>
      have a : j ∈ X := sub (show j ∈ ({j,i} : Set (Fin n)) from by simp)
      exact ⟨(effective_at a).trans h.1,(effective_part a e h.1).mpr h.2.1,
        fun k hk => h.2.2 _ ((effective_part a e h.1).mp hk)⟩
    | merge _ _ u v => exact ⟨u (Set.subset_union_left.trans sub) h.1,
        v (Set.subset_union_right.trans sub) h.2⟩
    | stretchBy _ _ u => exact u sub h
  | cut l α =>
    intro j hj
    have u : j ∈ X := sub hj
    refine ⟨effective_at u,fun k => ?_⟩
    rw [effective_at u,(h j hj).2 k]
    by_cases b : k ∈ X
    · rw [effective_at b]
    have t : root j ∈ X := e _ u _ (g j)
    rw [effective,ite_eq_right b]
    exact iff_of_false (fun v => b (e _ u _ v)) (fun v => b (v.symm ▸ t))
  | merge _ _ a b => exact ⟨a h.1 (Set.subset_union_left.trans sub),
        b h.2 (Set.subset_union_right.trans sub)⟩
  | rise _ _ a => exact a h sub

end Release
end NR53.Repair.Actual.Middle.Veil
