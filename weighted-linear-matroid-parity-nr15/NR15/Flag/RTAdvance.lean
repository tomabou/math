import NR15.Flag.RTRecord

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


variable {Z Z' : List (Fin n)} {init : Fin n → ℤ} {cuts : Postorder.Split.Table}
  {S : Finset (Fin n)}
local notation "r₀" => Old.replay τ y H₀
local notation "c₀" => rowBits n (Refill.File.rows y)

open NR15.Small.Screen.Dual.Terminal NR15.Small.Screen.Dual.Forecast.Sprint
open NR15.Small.Screen NR15.Small.Screen.Dual NR53.Phys.Reader.Collect
open NR15.Watch NR53.Branched.Reduce.Peel Postorder.Split
variable {κ' : Replace.Packet F} {vs : Refill.Fast.Ranges} {q₀ q₁ p₁ : Fin n → ℤ}
  {H₁ : Form F (Fin n → F)}
local notation "y₁" => emptyPage n (Refill.File.rows y) (stamp τ) (padAxes q₀ 0) κ
local notation "y₂" => emptyPage n (Refill.File.rows y) (stamp τ) (padAxes q₁ 0) κ'
local notation "r₁" => Old.replay τ y₁ F₀
local notation "r₂" => Old.replay τ y₂ H₁

open NR53.Repair.Actual.Sparse
variable {disp : Display F}

/-- At a slot of the old archive, the response need only use some
nonempty paired subcollection of the touched coordinates. -/
def Seen (root : Fin n → Fin n) (S : Finset (Fin n)) (π : Fin n → ℤ)
    (H : Form F (Fin n → F)) (u : Route F n Y) (m : ℕ) :=
  ∀ k < m, (∃ i ∈ S, i ∈ u.zone k) → Signal root S π H u k

def Advances {Y' : Type} (u : Route F n Y) (u' : Route F n Y')
    (m m' : ℕ) (S : Finset (Fin n)) :=
  ∀ o < m, (∃ i ∈ S, i ∈ u.zone o) →
    ∀ (A : Finset (Fin n)) (g : ℤ),
      (∀ i ∈ S, i ∈ u.zone o → i ∈ A ∧ crown u m i (o+1) ≤ g) →
    ∃ i ∈ A, Bounded (targets u' m' i S A g) (interval u' m' i) (40*S.card+4)

set_option maxHeartbeats 1100000
theorem run_to (f : DataAt τ y vs disp init H₀) (b : o < y.count) :
    ∃ m ≤ vs.1.1, ∃ l s, Segment r₀ c₀ o l s ∧ o+l = cut vs.1 m := by
  obtain ⟨k,e,v,d⟩ := f.flow.blocks.inside b
  rw [← f.flow.length e] at d
  exact ⟨k+1,e,_,_,suffix_segment (f.flow.interval e) v d,
    (Nat.add_sub_cancel' d.le).trans (f.flow.length e)⟩

theorem proceeds (a₀ : Old.Source τ y r α π p init J C W)
    (c : Old.Scene τ y r α p init J C W vs.1 H₀)
    (f : DataAt τ y vs disp init H₀) (g : ∀ i, init i ≤ π i + 8)
    (t : Trail τ y vs π init H₀ vs.1.1 κ' q₁ p₁ D)
    (u : Forecast.Sprint.Record τ y H₀ y.count κ' q₁ p₁ D H₁)
    (l : Seen (Recording.label τ) S π H₀ r₀ y.count) :
    Advances r₀ r₂ y.count κ'.1 S := by
  intro o b p A h d
  obtain ⟨m,e,y₀,s,r₀',r₁'⟩ := run_to f b
  obtain ⟨κ,q,P,G,t₁,z⟩ := t.stable f le_rfl e
  have j := t₁.edge
  rw [f.flow.blocks.last,← r₁'] at z
  rw [← r₁'] at j
  have t₂ := f.flow.blocks.upper e
  rw [← r₁'] at t₂
  obtain ⟨F₀,a₁⟩ := j.recorded a₀ c t₂
  obtain ⟨β,M,k⟩ := j.point.table
  obtain ⟨Q,i,u₀,v,y₁'⟩ := paid_at a₀ c r₀' t₂ (l o b p) g k
  have a₂ := (d i (v i u₀).1 (v i u₀).2)
  refine ⟨i,a₂.1,(below_at c t₂ a₁ u k z).lift
    (quoted (Edge.projected a₀ c t₂ k) F₀) a₂.1 ?_ ?_ y₁'⟩
  · exact fun j m => (d j (v j m).1 (v j m).2).1
  exact le_trans (sub_le_sub_left (tall_increasing r₀ i (Nat.add_le_add_left r₀'.positive o)) _)
    a₂.2


end NR15.Flag.RT
