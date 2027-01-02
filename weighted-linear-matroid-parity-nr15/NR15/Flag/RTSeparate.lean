import NR15.Flag.RTRegion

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

theorem away_zone (q : RunsTo u color m) (r : RunsTo u' color m')
    (v : Nearby u u' m m' δ i) (a : i ∈ A)
    (j₀ : k ∈ chainAt u' m' S A) (h : g = crown u' m' i (k+1) + δ)
    (e : g < u'.tall m' i) :
    ∃ o < m, (∃ i ∈ S, i ∈ u.zone o) ∧
      (∀ j ∈ S, j ∈ u.zone o → j ∈ A ∧ crown u m j (o+1) ≤ g) := by
  obtain ⟨b,d⟩ := mem_chainAt.mp j₀
  have f := live a d
  have h₀ : i ∈ S := (mem_filter.mp (show i ∈ signature S (u'.zone k) from d.symm ▸ a)).1
  have g₀ : 0 ≤ g := by
    have z : u'.tall (k+1) i ≤ u'.tall m' i := tall_increasing u' i (show k+1 ≤ m' from b)
    have := v.nonneg
    unfold crown at h
    omega
  obtain ⟨o,w,l⟩ := Age.exists (u:=u) (i:=i) (m:=m) (h:=u.tall m i - 1 - g)
    (by have := v.height;omega) (by omega)
  refine ⟨o,w,⟨i,h₀,l.live⟩,?_⟩
  intro j m₀ p
  constructor
  · have w₁ := (joined_iff q w l).mp p
    have w₂ := abs_le.mp (v.near j)
    rw [←d]
    unfold waitTime at w₁
    exact mem_filter.mpr ⟨m₀,(meets_iff r b f).mpr (by omega)⟩
  rw [← Vote.joint_crown q (k:=o+1) w (((q _ w).join _ _).mpr (.inr ⟨l.live,p⟩)),crown]
  have := l.stop
  omega

theorem ceiling (q : RunsTo u color m) (r : RunsTo u' color m')
    (v : Nearby u u' m m' δ i) (a : i ∈ A) (l : Advances u u' m m' S)
    (j₀ : k ∈ chainAt u' m' S A) (h : g = crown u' m' i (k+1) + δ) :
    Bounded (targets u' m' i S A g) (interval u' m' i) (40*S.card+4) := by
  by_cases e : g < u'.tall m' i
  · obtain ⟨o,b,p,t⟩ := away_zone q r v a j₀ h e
    obtain ⟨j,y,h₀⟩ := l o b p A g t
    exact linked r y a h₀
  have u₀ : targets u' m' i S A g = ∅ := by
    apply eq_empty_of_forall_notMem
    intro k w
    rw [part] at w
    obtain ⟨w,d⟩ := mem_filter.mp w
    obtain ⟨b,t⟩ := mem_chainAt.mp w
    have x := (Age.first r b (live a t)).stop
    have y := duration_nonneg u' k i
    unfold crown at d
    omega
  rw [u₀]
  intro B
  simp [overlap]
  positivity

theorem per_region (q : RunsTo u color m) (r : RunsTo u' color m')
    (v : Nearby u u' m m' δ i) (a : i ∈ A) (l : Advances u u' m m' S)
    (j₀ : (chainAt u' m' S A).Nonempty) :
    ∃ W ⊆ chainAt u' m' S A, (W.card:ℤ) ≤ δ + (40*S.card+4) ∧
      ∀ j ∈ A, ∀ t, (overlap (chainAt u' m' S A \ W) (interval u' m' j) t).card ≤ 4 := by
  obtain ⟨k,d,h⟩ := exists_min_image (chainAt u' m' S A) (fun k => crown u' m' i (k+1)) j₀
  obtain ⟨W,h₀,h₁,t⟩ := (ceiling q r v a l d rfl).discard
  let U := chainAt u' m' S A
  let V := targets u' m' i S A (crown u' m' i (k+1)+δ)
  have h₂ : V ⊆ U := by unfold V;rw [part];exact filter_subset _ _
  have h₃ : ((U \ V).card:ℤ) ≤ δ := fee_band r a δ v.nonneg h
  refine ⟨(U \ V) ∪ W, union_subset sdiff_subset (h₀.trans h₂),?_,?_⟩
  · have := card_union_le (U \ V) W
    omega
  intro j b x
  apply le_trans _ (t x)
  apply card_le_card
  intro l z
  obtain ⟨r₀,r₁⟩ := mem_filter.mp z
  obtain ⟨p,w⟩ := mem_sdiff.mp r₀
  rw [← common_interval r p a b] at r₁
  exact mem_filter.mpr ⟨mem_sdiff.mpr
    ⟨byContradiction (fun y => w (mem_union_left _ (mem_sdiff.mpr ⟨p,y⟩))),
      fun y => w (mem_union_right _ y)⟩,r₁⟩


end NR15.Flag.RT
