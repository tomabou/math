import NR15.Flag.RTHistory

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

def Each (κ : Replace.Packet F) (S : Finset (Fin n)) :=
  ∀ i ∈ S, ∃ W ⊆ range κ.1, W.card ≤ 52 * S.card ^ 2 ∧
    ∀ A, i ∈ A → ∀ t, (screen κ S A i t W).card ≤ 4

theorem each (q : RunsTo u color m) (r : RunsTo u' color κ.1)
    (v : ∀ i, Nearby u u' m κ.1 δ i) (l : Advances u u' m κ.1 S)
    (w : δ ≤ 8 * (S.card:ℤ)) (p : Quoted u' κ.1 κ) :
    Each κ S := by
  intro i a
  obtain ⟨W,hW,cW,tW⟩ := per_name q r (v i) l a w
  refine ⟨W,hW,cW,?_⟩
  intro A b t
  refine le_trans ?_ (tW A b (t-u'.tall κ.1 i))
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
  exact x


open NR15.Small.Screen.Dual.Terminal NR15.Small.Screen.Dual.Forecast.Sprint
open NR15.Small.Screen NR15.Small.Screen.Dual NR15.Small.Screen.Dual.Forecast NR53.Phys.Reader.Collect
open NR15.Watch NR53.Branched.Reduce.Peel Postorder.Split
open NR53.Repair.Actual.Sparse
variable {disp : Display F} {w : Sparse.Stage F} {vs : Refill.Fast.Ranges} {init : Fin n → ℤ}

theorem each_history (h : Sprint.History τ y vs disp r α π p init J C W w)
    (a₀ : Old.Source τ y r α π p init J C W)
    (g : ∀ i, init i ≤ π i + 8) (a : ∀ i, π i ≠ init i → i ∈ S)
    (v : Wide n y.tape)
    (l : ∀ H₀, physical H₀ = J → Seen (Recording.label τ) S π H₀ (Old.replay τ y H₀) y.count) :
    Each w.1.1.1.tape S := by
  obtain ⟨form,κ₁,q₂,P₂,D₂,w₁,op,c,f,t,s,g',l',u',rfl⟩ := h.record
  obtain ⟨γ,D,M,y₀,e,d⟩ := s.outcome a₀
  let x := emptyPage n y.rows y.root (padAxes (Gauge.charges κ₁ q₂) 0) (Gauge.resume κ₁ q₂)
  have a₁ : Refill.Fast.Good x w₁ := g'.good _ _
  obtain ⟨H₂,z⟩ := y₀.scene a₁.partition
  have b := quoted y₀ H₂
  have δ := slack_nonneg y.rows π init
  have h₁ := prices a₀ c f g t (H₂:=H₂) z.flow.rows b (l _ c.raw)
  exact each c.flow.rows z.flow.rows (s.nearly a₀ c v δ (H₀:=H₂) z.flow.rows)
    h₁ (budget _ a) b


end NR15.Flag.RT
