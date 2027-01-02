import NR15.Tier.WkHub
import NR15.Tier.WkRepeat
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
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


variable {Y' : Type} {u' : Route F n Y'} {h l₀ l₁ : ℤ} {m₀ m₁ d₁ t : ℕ}
variable {μ : Fin n → Prop}


/-- The two end strips cost their integer lengths. The middle has a single
black support and therefore needs only one ticket per off-pivot axis. -/
def tag (a b δ d : ℤ) :=
  if d < a+δ then d - (a-δ) else if b-δ ≤ d then 2*δ + d - (b-δ) else 4*δ

theorem tag_in {a b δ d : ℤ} (e : a-δ ≤ d) (f : d < b+δ) (p : 0 ≤ δ) :
    tag a b δ d ∈ Ico 0 (4*δ+1) := by
  rw [mem_Ico,tag];split_ifs <;> omega

theorem tag_eq {a b δ d t : ℤ} (e : a-δ ≤ d) (f : d < b+δ) (y : a-δ ≤ t) (w : t < b+δ)
    (p : 0 ≤ δ) (g : tag a b δ d = tag a b δ t) :
    d = t ∨ a+δ ≤ d ∧ d < b-δ ∧ a+δ ≤ t ∧ t < b-δ := by
  rw [tag,tag] at g
  split_ifs at g <;> omega

variable {δ : ℤ} {m' : ℕ}
theorem hit_limit {S : Finset ℕ}
    (q : RunsTo u color m) (q' : RunsTo u' color m') (b : Band u color m k t)
    (r : Nearby u u' m m' δ i) (v : SparseAt u' color m')
    (e : ∀ l ∈ S, l < m' ∧ u'.col l i ≠ 0 ∧
      crown u m i t - δ ≤ crown u' m' i (l+1) ∧
      crown u' m' i (l+1) < crown u m i k + δ) :
    (S.card:ℤ) ≤ 4*δ+1 := by
  let code := fun l => tag (crown u m i t) (crown u m i k) δ (crown u' m' i (l+1))
  have fit : Set.MapsTo code S (Ico 0 (4*δ+1) : Finset ℤ) := by
    intro l h
    obtain ⟨_,_,g,d⟩ := e l h
    exact tag_in g d r.nonneg
  have once : Set.InjOn code S := by
    intro l h w y a
    obtain ⟨p,z,d,f⟩ := e l h
    obtain ⟨p',z',d',f'⟩ := e w y
    have x := ((q' _ p).support _ z).1
    have x' := ((q' _ p').support _ z').1
    rcases tag_eq d f d' f' r.nonneg a with m₀|⟨a₄,a₁,a₂,a₃⟩
    · rcases lt_trichotomy l w with g|g|g
      · exact ((crown_lower q' g p' x').ne m₀.symm).elim
      · exact g
      exact ((crown_lower q' g p x).ne m₀).elim
    exact v _ _ _ p p' z z' (fun j g => (mid_black q q' b g r p x a₄ a₁).trans
      (mid_black q q' b g r p' x' a₂ a₃).symm)
  have c := card_le_card_of_injOn code fit once
  rw [Int.card_Ico] at c
  have := r.nonneg
  omega

end NR15.Radius
