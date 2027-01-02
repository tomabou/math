import NR15.Tier.WlTags
import NR15.Tier.WlBand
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
def exposed (u : Route F n Y) (m : ℕ) (μ : Fin n → Prop) (i : Fin n) (bottom : ℤ) :=
  (range m).filter (fun l => u.col l i ≠ 0 ∧ (∀ j ∈ u.zone l, ¬ μ j) ∧
    bottom < u.tall (l+1) i)

theorem exposed_bound (q : RunsTo u color m) (q' : RunsTo u' color m')
    (b : Margin u color μ m k t i) (r : Nearby u u' m m' δ i)
    (v : SparseAt u' color m') :
    ((exposed u' m' μ i (u.tall k i - δ)).card:ℤ) ≤ 4*δ+1 := by
  apply hit_limit q q' b.toBand r v
  intro l y
  obtain ⟨g,e,f,h⟩ := mem_filter.mp y
  have c := mem_range.mp g
  exact ⟨c,e,unmarked_range q q' b r c ((q' _ c).support _ e).1 f h⟩

theorem same_peer (q : RunsTo u color m) (a : u.owner 0 i = u.owner 0 j) :
    meetAt u m i j = u.tall m i := by
  have b := meets_lower q (Nat.zero_le _) a
  rw [crown,show u.tall 0 i = 0 from sum_range_zero _, sub_zero] at b
  refine le_antisymm (sum_le_sum ?_) b
  intro x _
  split_ifs <;> first | omega | tauto

theorem nearby (q : RunsTo u color m) (q' : RunsTo u' color m')
    (e : ∀ i j, root i = root j → u.owner 0 i = u.owner 0 j) (e' : ∀ i j, root i = root j → u'.owner 0 i = u'.owner 0 j)
    (p : 0 ≤ δ) (z : u'.tall m' i ≤ u.tall m i)
    (w : u.tall m i ≤ u'.tall m' i + δ)
    (h : ∀ j, root i ≠ root j → |meetAt u m i j - meetAt u' m' i j| ≤ δ) :
    Nearby u u' m m' δ i := by
  refine ⟨p,z,?_⟩
  intro j
  by_cases k : root i = root j
  · rw [same_peer q (e _ _ k),same_peer q' (e' _ _ k),abs_le]
    omega
  exact h _ k

end NR15.Radius
