import NR15.Flag.RTAdvance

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

def chainAt (u : Route F n Y) (m : ℕ) (S A : Finset (Fin n)) :=
  (range m).filter (fun k => signature S (u.zone k) = A)

theorem mem_chainAt : k ∈ chainAt u m S A ↔ k < m ∧ signature S (u.zone k) = A :=
  by simp [chainAt]

theorem common_after (q : RunsTo u color m) (v : k ∈ chainAt u m S A)
    (a : i ∈ A) (b : j ∈ A) : crown u m i (k+1) = crown u m j (k+1) := by
  obtain ⟨d,h⟩ := mem_chainAt.mp v
  exact Vote.joint_crown q d (((q _ d).join _ _).mpr (.inr ⟨live a h, live b h⟩))

theorem common_interval (q : RunsTo u color m) (v : k ∈ chainAt u m S A)
    (a : i ∈ A) (b : j ∈ A) : interval u m i k = interval u m j k := by
  obtain ⟨d,h⟩ := mem_chainAt.mp v
  rw [interval,interval,front,front,layer_crown q d (live a h) (live b h)]

theorem part (u : Route F n Y) (m : ℕ) (i : Fin n) (S A : Finset (Fin n)) (h : ℤ) :
    targets u m i S A h = (chainAt u m S A).filter (fun k => h ≤ crown u m i (k+1)) := by
  ext k; simp [targets,chainAt,and_assoc]

theorem linked (q : RunsTo u color m) (a : i ∈ A) (b : j ∈ A)
    (h : Bounded (targets u m i S A g) (interval u m i) t) :
    Bounded (targets u m j S A g) (interval u m j) t := by
  have r (t : ℤ) : overlap (targets u m j S A g) (interval u m j) t =
      overlap (targets u m i S A g) (interval u m i) t := by
    ext k
    simp only [overlap,part,mem_filter]
    by_cases v : k ∈ chainAt u m S A
    · rw [common_after q v a b,common_interval q v a b]
    simp [v]
  intro B
  simp_rw [r]
  exact h B

theorem fee_band (q : RunsTo u color m) (a : i ∈ A)
    (δ : ℤ) (s : 0 ≤ δ) (lo : ∀ k ∈ chainAt u m S A, g ≤ crown u m i (k+1)) :
    ((chainAt u m S A \ targets u m i S A (g+δ)).card:ℤ) ≤ δ := by
  have t : (chainAt u m S A \ targets u m i S A (g+δ)).card ≤
      (Ico g (g+δ)).card := by
    apply card_le_card_of_injOn (fun k => crown u m i (k+1))
    · intro k v
      rw [part] at v
      obtain ⟨b,e⟩ := mem_sdiff.mp v
      exact mem_Ico.mpr ⟨lo k b,lt_of_not_ge (fun z => e (mem_filter.mpr ⟨b,z⟩))⟩
    intro k x l y z
    obtain ⟨a₀,h₀⟩ := mem_chainAt.mp (mem_sdiff.mp x).1
    obtain ⟨a₁,h₁⟩ := mem_chainAt.mp (mem_sdiff.mp y).1
    rcases lt_trichotomy k l with w|w|w
    · exact absurd z.symm (crown_lower q w a₁ (live a h₁)).ne
    · exact w
    exact absurd z (crown_lower q w a₀ (live a h₀)).ne
  rw [Int.card_Ico] at t
  omega


end NR15.Flag.RT
