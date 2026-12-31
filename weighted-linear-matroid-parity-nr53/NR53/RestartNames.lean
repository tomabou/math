import NR53.RefillForest
import NR53.SheetOpen

/-! Separate original pairs from auxiliary unit columns and their isolated partners. These tests are used only in the proof of the rebuilt state. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restart
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {a : ↥S} {x : Refill.File F}
  {C B : Matrix (Fin n) (Fin n) F} {H D₀ : Form F (Fin n → F)}
  {f g : Fin n → Fin n} {π s q t : Fin n → ℤ}
  {P₀ Q₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
  {G R₀ : Fin n → FamilyOut F (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}

abbrev Units (τ : Reprice.Task (Ordinary.Name p S) n) (a : ↥S) := τ.fst (.inr a)
abbrev gate (τ : Reprice.Task (Ordinary.Name p S) n) (a : ↥S) := τ.snd (.inr a)
def mate (τ : Reprice.Task (Ordinary.Name p S) n) (i : Fin n) := τ.fst (τ.name i)
def realm (τ : Reprice.Task (Ordinary.Name p S) n) := Set.range (layout τ).leg
def active (τ : Reprice.Task (Ordinary.Name p S) n) := {i | ¬dummyRow τ i}

theorem gate_pair (τ : Reprice.Task (Ordinary.Name p S) n) (a : ↥S) :
    Units τ a ≠ gate τ a := τ.diff _

theorem unit_inj (τ : Reprice.Task (Ordinary.Name p S) n) : Function.Injective (Units τ) :=
  (layout τ).inj

theorem gate_inj (τ : Reprice.Task (Ordinary.Name p S) n) : Function.Injective (gate τ) :=
  fun _ _ e => Sum.inr.inj (congrArg Prod.fst (τ.place.injective e))

@[simp] theorem mate_gate (τ : Reprice.Task (Ordinary.Name p S) n) (a : ↥S) :
    mate τ (gate τ a) = Units τ a := by simp [mate,gate,Units]

@[simp] theorem gate_label (τ : Reprice.Task (Ordinary.Name p S) n) (a : ↥S) :
    Recording.label τ (gate τ a) = gate τ a := by simp [Recording.label,gate]

@[simp] theorem unit_label (τ : Reprice.Task (Ordinary.Name p S) n) (a : ↥S) :
    Recording.label τ (Units τ a) = gate τ a := by simp [Recording.label,gate,Units]

theorem gate_out (τ : Reprice.Task (Ordinary.Name p S) n) (a : ↥S) : gate τ a ∉ realm τ := by
  rw [realm,on_leg]
  simp [gate]

theorem unit_out (τ : Reprice.Task (Ordinary.Name p S) n) (a : ↥S) : Units τ a ∉ realm τ := by
  rw [realm,on_leg]
  simp [Units]

theorem unit_active (τ : Reprice.Task (Ordinary.Name p S) n) (a : ↥S) : Units τ a ∈ active τ := by
  rintro ⟨b,e⟩
  exact Bool.false_ne_true (congrArg Prod.snd (τ.place.injective e))

theorem real_active (τ : Reprice.Task (Ordinary.Name p S) n) : realm τ ⊆ active τ := by
  rintro _ h ⟨a,rfl⟩
  exact gate_out τ a h

theorem external (e : i ∉ realm τ) : ∃ a, i = Units τ a ∨ i = gate τ a := by
  cases h : τ.name i with
  | inl j => exact (e ((on_leg _).mpr ⟨j,h⟩)).elim
  | inr a => exact ⟨a,τ.pairs _ h⟩

theorem root_in (e : i ∈ realm τ) : Recording.label τ i ∈ realm τ := by
  obtain ⟨j,g⟩ := (on_leg _).mp e
  exact (on_leg _).mpr ⟨j,by simp [Recording.label,g]⟩

theorem gate_part (τ : Reprice.Task (Ordinary.Name p S) n) (a : ↥S) (i : Fin n) :
    Recording.label τ i = gate τ a ↔ i = Units τ a ∨ i = gate τ a := by
  constructor
  · intro v
    have d : τ.name i = .inr a := by simpa [Recording.label,gate] using congrArg τ.name v
    exact τ.pairs _ d
  rintro (rfl|rfl)
  · exact unit_label _ _
  · exact gate_label _ _

def realPair (τ : Reprice.Task (Ordinary.Name p S) n) (j i : Fin n) :=
  ∃ a : Fin p, j = τ.snd (.inl a) ∧ i = τ.fst (.inl a)

theorem realPair.labels (e : realPair τ j i) :
    Recording.label τ j = j ∧ Recording.label τ i = j := by
  obtain ⟨a,rfl,rfl⟩ := e
  simp [Recording.label]

theorem pair_labels (e : α.Pairs (realPair τ)) :
    α.Pairs (fun j i => Recording.label τ j = j ∧ Recording.label τ i = j) := by
  induction α with
  | void => trivial
  | pair => exact realPair.labels e
  | merge _ _ a b => exact ⟨a e.1,b e.2⟩
  | stretchBy _ _ q => exact q e

theorem pair_even (e : α.Pairs (realPair τ)) (a : Rates (layout τ) J w L π) :
    α.EvenFees π := by
  apply e.even
  rintro j i ⟨b,rfl,rfl⟩
  change (π ((layout τ).leg (b,false)) + π ((layout τ).leg (b,true))) % 2 = 0
  rw [a.pair,pairFee]
  split <;> omega

end NR53.Branched.Restart
