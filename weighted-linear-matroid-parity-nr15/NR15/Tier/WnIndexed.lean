import NR15.Tier.WlHits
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

variable {δ : ℤ} {m' : ℕ}

theorem indexed_limit {S : Finset ℕ}
    (q : RunsTo u color m) (q' : RunsTo u' color m') (b : Band u color m k t)
    (r : Nearby u u' m m' δ i) (v : ∀ k t, k ∈ S → t ∈ S → (∀ j, color j = true → (j ∈ u'.zone k ↔ j ∈ u'.zone t)) → k = t)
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
    exact v _ _ h y (fun j g => (mid_black q q' b g r p x a₄ a₁).trans
      (mid_black q q' b g r p' x' a₂ a₃).symm)
  have c := card_le_card_of_injOn code fit once
  rw [Int.card_Ico] at c
  have := r.nonneg
  omega



def KeyedAt (u : Route F n Y) (color : Fin n → Bool) (m : ℕ) (f : ℕ → Bool) :=
  ∀ i k t, k < m → t < m → u.col k i ≠ 0 → u.col t i ≠ 0 →
    f k = f t → (∀ j, color j = true → (j ∈ u.zone k ↔ j ∈ u.zone t)) → k = t

theorem exposed_keyed {f : ℕ → Bool}
    (q : RunsTo u color m) (q' : RunsTo u' color m')
    (b : Margin u color μ m k t i) (r : Nearby u u' m m' δ i)
    (v : KeyedAt u' color m' f) :
    ((exposed u' m' μ i (u.tall k i - δ)).card:ℤ) ≤ 8*δ+2 := by
  let S := exposed u' m' μ i (u.tall k i - δ)
  have x (d : Bool) : ((S.filter (fun o => f o = d)).card:ℤ) ≤ 4*δ+1 := by
    refine indexed_limit q q' b.toBand r ?_ ?_
    · intro k l a z h
      obtain ⟨a,x⟩ := mem_filter.mp a
      obtain ⟨z,y⟩ := mem_filter.mp z
      obtain ⟨a',j,_⟩ := mem_filter.mp a
      obtain ⟨b',t,_⟩ := mem_filter.mp z
      exact v i k l (mem_range.mp a') (mem_range.mp b') j t (x.trans y.symm) h
    intro l y
    obtain ⟨g,e,f,h⟩ := mem_filter.mp (mem_filter.mp y).1
    have c := mem_range.mp g
    exact ⟨c,e,unmarked_range q q' b r c ((q' _ c).support _ e).1 f h⟩
  have h : S = S.filter (fun i => f i = true) ∪ S.filter (fun i => f i = false) := by
    ext i
    simp only [mem_union,mem_filter]
    cases f i <;> simp
  change (S.card:ℤ) ≤ _
  have e := card_union_le (S.filter (fun i => f i = true)) (S.filter (fun i => f i = false))
  rw [← h] at e
  have := x true;have := x false
  omega

end NR15.Radius
