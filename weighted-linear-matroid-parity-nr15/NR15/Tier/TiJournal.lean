import NR15.Tier.ThJournal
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

theorem labels_iff :
    Tests (Refill.localName root)
      (fun l α => Refill.Labels root root (.cut l α)) γ ↔ Refill.Labels root root γ := by
  induction γ with
  | real | cut => rfl
  | merge _ _ a b => exact and_congr a b
  | rise _ _ a => exact a

theorem lasting_iff :
    Tests (fun _ _ => True) (fun l α => (Upper.cut l α).Lasting root s) γ ↔
      γ.Lasting root s := by
  induction γ with
  | real α => exact iff_of_true (all_trivial α) True.intro
  | cut => rfl
  | merge _ _ a b => exact and_congr a b
  | rise _ _ a => exact a

structure Admissible (root μ : Fin n → Fin n) (π s : Fin n → ℤ) (γ : Upper (Fin n)) : Prop where
  uniform : γ.uniform s
  labels : Refill.Labels root root γ
  fees : γ.FitsLeaves π s
  lasts : γ.Lasting root s
  swaps : OnPairs (fun i j => μ i = j ∧ μ j = i) γ
  large : Spacious γ

theorem Admissible.along (u : Admissible root μ π s γ) (g : Mixed.Across γ ζ) :
    Admissible root μ π s ζ :=
  ⟨uniform_test.mp (g.labels _ _ (uniform_test.mpr u.uniform)),
    labels_iff.mp (g.labels _ _ (labels_iff.mpr u.labels)),
    fee_test.mp (g.labels _ _ (fee_test.mpr u.fees)),
    lasting_iff.mp (g.labels _ _ (lasting_iff.mpr u.lasts)),
    g.labels _ _ u.swaps, g.labels _ _ u.large⟩

theorem Admissible.posted (u : Admissible root μ π s γ)
    (g : Logbook xs γ root π p s P A₀) :
    Admissible root μ (Fold.posted xs π) s γ := by
  have r := g.partners u.large u.swaps
  have locked (i) (h : i ∈ γ.hidden) : Fold.posted xs π i = π i := by
    rw [Fold.posted,(Mixed.untouched (g.external u.large) r
      (i:=i) (fun z => z h)).2,add_zero]
  refine ⟨u.uniform,u.labels,fee_test.mp ?_,u.lasts,u.swaps,u.large⟩
  refine Mixed.transfer (fee_test.mpr u.fees) u.swaps ?_ ?_
  · intro i j f b
    rw [Mixed.pair_sum r b.2 b.1]
    exact f
  intro l α h f
  exact Upper.FitsLeaves.congr f (fun i m => ⟨(locked _ (h m)).symm,rfl⟩)

theorem log_ripe (g : Logbook xs γ root π p s P A₀) : Ripe γ := by
  induction g with
  | void | pair => rfl
  | cut => trivial
  | merge _ _ _ _ _ a b => exact ⟨a,b⟩
  | raise _ _ _ _ _ _ _ _ _ a => exact a
  | adjust _ _ _ a => exact a

structure Approved (m : Menu n) (root μ : Fin n → Fin n) (π s : Fin n → ℤ) (X : Set (Fin n)) :
    Prop where
  pair : ∀ j i, j ∈ X → i ∈ X → m.pair j i → root j = j → part root j = {j,i} →
    s j = s i ∧ (π i + π j) % 2 = 0 ∧ μ j = i ∧ μ i = j
  cut : ∀ j l α, α.zone ⊆ X → m.cut j l α → j ∈ α.zone → part root j = α.zone →
    (Upper.cut l α).FitsLeaves π s ∧ (Upper.cut l α).Lasting root s ∧ ¬TwoAxes α.zone

theorem Approved.of_matches (h : Approved m root μ π s X) (a : Matches m root γ)
    (sub : γ.zone ⊆ X) : Admissible root μ π s γ := by
  induction a with
  | empty => exact ⟨trivial,trivial,trivial,trivial,trivial,trivial⟩
  | @pair i j u hj hp =>
    obtain ⟨b,c,d⟩ := h.pair j i (sub (show j ∈ ({j,i} : Set (Fin n)) from by simp))
      (sub (show i ∈ ({j,i} : Set (Fin n)) from by simp)) u hj hp
    have parts (k : Fin n) : root k = j ↔ k = j ∨ k = i := by
      change k ∈ part root j ↔ _
      rw [hp]
      simp
    exact ⟨b,⟨hj,(parts i).mpr (.inr rfl),fun k => (parts k).mp⟩,c,trivial,d,trivial⟩
  | @cut l α j a pin hp =>
    obtain ⟨c,d,e⟩ := h.cut j l α sub a pin hp
    have parts (k : Fin n) : k ∈ α.zone ↔ root k = j := by rw [← hp]; rfl
    exact ⟨trivial,fun i hi => ⟨rfl,fun k => by rw [(parts i).mp hi];exact parts k⟩,
      c,d,trivial,fun i k u => e ⟨i,k,fun _ => @u _⟩⟩
  | merge _ _ a b =>
    have l := a (Set.subset_union_left.trans sub)
    have r := b (Set.subset_union_right.trans sub)
    exact ⟨⟨l.uniform,r.uniform⟩,⟨l.labels,r.labels⟩,⟨l.fees,r.fees⟩,
      ⟨l.lasts,r.lasts⟩,⟨l.swaps,r.swaps⟩,⟨l.large,r.large⟩⟩
  | rise _ a => obtain ⟨b,c,d,e,f,g⟩ := a sub; exact ⟨b,c,d,e,f,g⟩

end Release
end NR53.Repair.Actual.Middle.Veil
