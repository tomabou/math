import NR15.Flag.RTNames

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.RT
open NR15.Radius NR15.Height NR15.Tier.Track
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable [NeZero n] {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}

variable {α γ : Spin.Structure (Fin n)} {T' : FamilyOut F (Fin n)}
  {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' p' σ' : Fin n → ℤ} {chk : Check F (Fin n)} {Y₀ : Set (Fin n)}
  {F₀ : Form F (Fin n → F)} {G : Matrix (Fin n) (Fin n) F}


variable {Y' Y'' : Type} {u' : Route F n Y'} {u₀ : Route F n Y''}
  {k₀ m₀ m' t₀ : ℕ} {h h₁ δ g t : ℤ} {A S : Finset (Fin n)}

def screen (κ : Replace.Packet F) (S A : Finset (Fin n)) (i : Fin n)
    (t : ℤ) (W : Finset ℕ) :=
  (range κ.1 \ W).filter (fun k => S.filter ((orderTag n κ).zone k) = A ∧
    t ∈ levels (orderTag n κ) i k)

/-- The local, one-cell version, independent of the allocation of the
cell within the whole matrix. -/
def Few (κ : Replace.Packet F) (S : Finset (Fin n)) :=
  ∃ W ⊆ range κ.1, W.card ≤ 52 * S.card ^ 3 ∧
    ∀ i ∈ S, ∀ A ⊆ S, i ∈ A → ∀ t, (screen κ S A i t W).card ≤ 4

theorem few (q : RunsTo u color m) (r : RunsTo u' color κ.1)
    (v : ∀ i, Nearby u u' m κ.1 δ i) (l : Advances u u' m κ.1 S)
    (w : δ ≤ 8 * (S.card:ℤ)) (p : Quoted u' κ.1 κ) :
    Few κ S := by
  choose! W hW cW tW using fun i (a : i ∈ S) => per_name q r (v i) l a w
  refine ⟨S.biUnion W,?_,?_,?_⟩
  · intro k g
    obtain ⟨i,e,b⟩ := mem_biUnion.mp g
    exact hW i e b
  · calc
      _ ≤ ∑ i ∈ S, (W i).card := card_biUnion_le
      _ ≤ ∑ _ ∈ S, 52*S.card^2 := sum_le_sum cW
      _ = S.card * (52*S.card^2) := by rw [sum_const,smul_eq_mul]
      _ = _ := by ring
  intro i a A _ b t
  refine le_trans ?_ (tW i a A b (t-u'.tall κ.1 i))
  apply card_le_card
  intro k e
  obtain ⟨f,v,y⟩ := mem_filter.mp e
  obtain ⟨g,x⟩ := mem_sdiff.mp f
  have z := mem_range.mp g
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_chainAt.mpr ⟨z,?_⟩,?_
    ⟩,(p.level z i t).mp y⟩
  · rw [p.area _ z]
    rw [← v]
    ext l
    simp only [signature,mem_filter]
    rfl
  exact fun u => x (mem_biUnion.mpr ⟨i,a,u⟩)

theorem budget (a : ℕ) {π init : Fin n → ℤ}
    (h : ∀ i, π i ≠ init i → i ∈ S) :
    NR15.Radius.slack a π init ≤ 8 * (S.card:ℤ) := by
  unfold Radius.slack
  have b : widthDiff π init ≤ S.card :=
    card_le_card (fun i e => h i (mem_filter.mp e).2)
  exact mul_le_mul_of_nonneg_left
    (Int.ofNat_le.mpr ((min_le_left _ _).trans b)) (by decide)


end NR15.Flag.RT
