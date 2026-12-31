import NR53.DunlinPairBoth
import NR53.WagtailMoveFibre
import NR53.WideLabLedgerFilled
import NR53.RestartEmbed
import NR53.DunlinChoiceClosed

/-! Fibre equality is sufficient for membership in every real query. The same test descends through a restriction of physical coordinates. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger
open Matrix Finset Module Skew
open scoped Classical
variable {F V : Type} [Field F] [DecidableEq F]
  {n m t : ℕ} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m}
  {g h : V} {l l' : List V} {B : Base V n} {D D' : V → Act F n}
  {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {L S : Set (Fin n)} {a b i j : Fin n} {p s : Fin n → ℤ}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {A Z : Form F (Fin n → F)} {G R : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
variable {H : Form F (Fin m → F)} {Y : List (Fin m)}
  {x : Ext F (Fin n → F)} {X : List (Fin n)}
open Crop
variable [Fintype V] {c : Upper (Fin m)}
  {ρ : Fin m → Fin m} {π χ p₀ s₀ : Fin m → ℤ}
  {k j₀ : Fin m}
variable {E E' B₀ B₁ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {z : Ext F (Fin m → F)} {W Y₀ Y₁ : List (Fin m)}
  {M N : Form F (Fin m → F)} {φ : Fin m → Fin m} {w b₁ : ℤ}
  {Q : FamilyOut F (Fin m)}
open NR53.Branched
open scoped symmDiff
variable {r p₁ : ℕ} {S T : Selection r} {J V₀ : Selection p₁}
  {τ : Reprice.Task (Ordinary.Name p₁ S) m}
  {τ' : Reprice.Task (Ordinary.Name p₁ T) t}
  {a₀ : Layout p₁ S m} {K : Mat F r p₁}
  {G₀ G₁ : Ext F (Fin t → F) ≃ₗ[F] Ext F (Fin t → F)}
variable {i₀ : Fin m} {δ₀ : Fin n → ℤ} {d₀ : ℕ} {L₀ : Prices r d₀}
  {costs : Fin p₁ → ℤ} {K₀ K₁ : Selection p₁}
open Phys Phys.Reader Refill
variable [DecidableEq V] {Γ : V → Spin.Structure (Fin m)} {β : Spin.Structure (Fin m)}
  {S₀ : Finset V} {root : Fin m → Fin m} {Z₀ : List (Fin m)}

theorem same_real (v : Recording.label τ k = Recording.label τ j₀) :
    k ∈ (Branched.layout τ).order V₀ ↔ j₀ ∈ (Branched.layout τ).order V₀ := by
  have a : τ.name k = τ.name j₀ := by simpa [Recording.label] using congrArg τ.name v
  rw [from_leg,from_leg,a]

theorem real_closed (u : β.Pairs (localName root))
    (a : ∀ i ∈ β.zone, Recording.label τ (root i) = Recording.label τ i) :
    β.Closed ((Branched.layout τ).order V₀) := by
  induction β with
  | void => trivial
  | pair j i =>
    obtain ⟨v,w,_⟩ := (show localName root j i from u)
    apply same_real
    rw [← a j (by simp [Structure.zone]),← a i (by simp [Structure.zone]),v,w]
  | merge _ _ p q =>
    exact ⟨p u.1 (fun i m => a i (.inl m)),q u.2 (fun i m => a i (.inr m))⟩
  | stretchBy _ _ q => exact q u a

theorem pull_closed {α : Spin.Structure (Fin n)} (u : Crop.Frame e α β)
    (a : α.Closed X) (h : ∀ i, e i ∈ X ↔ i ∈ Y) : β.Closed Y := by
  induction u with
  | void => trivial
  | @pair j i =>
    rw [Structure.Closed,← h,← h]
    exact a
  | merge _ _ p q => exact ⟨p a.1,q a.2⟩
  | raise _ _ t => exact t a

theorem old_order {α : Spin.Structure (Fin n)}
    {τ₀ : Reprice.Task (Ordinary.Name p₁ T) n}
    (q : respects (Recording.label τ₀) α) (u : Crop.Frame e α β)
    (a : ∀ i, e ((Branched.layout τ).leg i) = (Branched.layout τ₀).leg i) :
    β.Closed ((Branched.layout τ).order V₀) := by
  apply pull_closed (X:=(Branched.layout τ₀).order V₀) u
    (q.closed (fun _ _ h => same_real h))
  intro i
  rw [Layout.real,Layout.real]
  apply exists_congr
  intro j
  apply and_congr_right
  intro _
  apply exists_congr
  intro b
  rw [← a,e.injective.eq_iff]

/-! The filled forest uses the original two physical columns at every real leaf, including the leaves inside virtual blocks. -/
theorem Filled.closed_order (a : Filled Γ c β S₀) (d : c.Separate)
    (r : Refill.Labels root ρ c)
    (vis : ∀ i ∈ c.zone, i ∉ c.hidden → Recording.label τ (root i) = Recording.label τ i)
    (low : ∀ g, (Γ g).Closed ((Branched.layout τ).order V₀)) :
    β.Closed ((Branched.layout τ).order V₀) := by
  induction a with
  | real α => exact real_closed r (fun i h => vis i h (by simp [Upper.hidden]))
  | @cut _ _ g _ => exact low g
  | merge _ _ _ u v =>
    rw [Upper.Separate] at d
    refine ⟨u d.1 r.1 ?_,v d.2.1 r.2 ?_⟩
    · intro i m h
      exact vis i (.inl m) (mt (hidden_child d.2.2 m).mp h)
    · intro i m h
      refine vis i (.inr m) ?_
      rw [Upper.hidden,Set.union_comm,hidden_child d.2.2.symm m]
      exact h
  | rise _ u => exact u d r vis

theorem Filled.aligned (a : Filled Γ c β S₀) (d : c.Separate)
    (r : Refill.Labels root ρ c) (q : UpperFile.Wave.Named τ c root)
    (low : ∀ g V₀, (Γ g).Closed ((Branched.layout τ).order V₀)) :
    Branched.Aligned (Branched.layout τ) β :=
  ⟨a.zone.symm.trans q.zone,fun V₀ => a.closed_order d r q.visible (fun g => low g V₀)⟩

theorem both_pairs {q₀ : Fin m → ℤ} (h : Branched.Aligned (Branched.layout τ) β)
    (b : Spin.Built true β π q₀ χ Q E) : β.Pairs (Restart.eitherWay τ) :=
  Restart.first_pair h b

end NR53.Wedge.Spin.Deferred.Ledger
