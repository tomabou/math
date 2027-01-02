import NR15.Flag.RTSeparate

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

def groups (u : Route F n Y) (m : ℕ) (S : Finset (Fin n)) (i : Fin n) :=
  ((range m).image (fun k => signature S (u.zone k))).filter (i ∈ ·)

theorem listed : A ∈ groups u m S i ↔ i ∈ A ∧ (chainAt u m S A).Nonempty := by
  simp only [groups,mem_filter,mem_image,mem_range,Finset.Nonempty,mem_chainAt,and_comm]

theorem names_bound (q : RunsTo u color m) (S : Finset (Fin n)) (i : Fin n) :
    (groups u m S i).card ≤ S.card := by
  have h : (groups u m S i).card ≤ (Ico 1 (S.card+1)).card := by
    apply card_le_card_of_injOn Finset.card
    · intro A v
      obtain ⟨g,k,e⟩ := listed.mp v
      obtain ⟨_,rfl⟩ := mem_chainAt.mp e
      exact mem_Ico.mpr ⟨card_pos.mpr ⟨i,g⟩,Nat.lt_succ_of_le (card_filter_le _ _)⟩
    intro A v B w y
    obtain ⟨a,k,e⟩ := listed.mp v
    obtain ⟨b,l,f⟩ := listed.mp w
    obtain ⟨k₁,x⟩ := mem_chainAt.mp e
    obtain ⟨l₁,z⟩ := mem_chainAt.mp f
    rcases le_total k l with h₁|h₁
    · apply eq_of_subset_of_card_le _ y.ge
      rw [← x,← z]
      exact fun _ e => mem_filter.mpr ⟨(mem_filter.mp e).1,
        nested_zone q h₁ l₁ (live a x) (live b z) (mem_filter.mp e).2⟩
    symm
    apply eq_of_subset_of_card_le _ y.le
    rw [← x,← z]
    exact fun _ e => mem_filter.mpr ⟨(mem_filter.mp e).1,
      nested_zone q h₁ k₁ (live b z) (live a x) (mem_filter.mp e).2⟩
  simpa using h

theorem per_name (q : RunsTo u color m) (r : RunsTo u' color m')
    (v : Nearby u u' m m' δ i) (l : Advances u u' m m' S) (a : i ∈ S)
    (w : δ ≤ 8 * (S.card:ℤ)) :
    ∃ W ⊆ range m', W.card ≤ 52 * S.card ^ 2 ∧
      ∀ A, i ∈ A → ∀ t, (overlap (chainAt u' m' S A \ W) (interval u' m' i) t).card ≤ 4 := by
  have e : 0 < S.card := card_pos.mpr ⟨i,a⟩
  let V := groups u' m' S i
  have c (A) (_g : A ∈ V) : ∃ W ⊆ chainAt u' m' S A, W.card ≤ 52 * S.card ∧
      ∀ t, (overlap (chainAt u' m' S A \ W) (interval u' m' i) t).card ≤ 4 := by
    obtain ⟨d,x⟩ := listed.mp _g
    obtain ⟨W,z,h,g⟩ := per_region q r v d l x
    exact ⟨W,z,by omega,g _ d⟩
  choose! R hR cR gR using c
  refine ⟨V.biUnion R,?_,?_,?_⟩
  · intro k g
    obtain ⟨A,e,v⟩ := mem_biUnion.mp g
    exact mem_range.mpr (mem_chainAt.mp (hR A e v)).1
  · calc
      _ ≤ ∑ A ∈ V, (R A).card := card_biUnion_le
      _ ≤ ∑ _ ∈ V, 52 * S.card := sum_le_sum cR
      _ = V.card * (52 * S.card) := by rw [sum_const,smul_eq_mul]
      _ ≤ S.card * (52 * S.card) := Nat.mul_le_mul_right _ (names_bound r S i)
      _ = _ := by ring
  intro A g t
  by_cases d : (chainAt u' m' S A).Nonempty
  · have j : A ∈ V := listed.mpr ⟨g,d⟩
    apply le_trans _ (gR A j t)
    apply card_le_card
    apply filter_subset_filter
    intro k e
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp e).1,fun w =>
      (mem_sdiff.mp e).2 (mem_biUnion.mpr ⟨A,j,w⟩)⟩
  simp [overlap,not_nonempty_iff_eq_empty.mp d]


end NR15.Flag.RT
