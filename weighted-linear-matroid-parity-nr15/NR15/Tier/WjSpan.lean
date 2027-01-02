import NR15.Tier.WfCut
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

variable {init : Fin n → ℤ} {cuts : Postorder.Split.Table}
local notation "r₀" => Old.replay τ y H₀
local notation "u₀" => Route.columns r₀ o b
local notation "k₀" => onChildren (Route.owner r₀ (o+b)) (Route.contact r₀ o)

open NR53.Branched.Reduce.Peel

theorem zero_or_peer (g : Wide n κ) (e : i ∈ area n κ k)
    (w : k < κ.1) (l : Binary root) :
    ∃ j ∈ area n κ k, root i ≠ root j := by
  by_contra! h
  apply g k w
  by_cases y : ∃ j ∈ area n κ k, j ≠ i
  · obtain ⟨j,u,v⟩ := y
    refine ⟨i,j,Set.Subset.antisymm (fun t a => ?_) ?_⟩
    · by_cases z : t = i
      · exact Or.inl z
      exact Or.inr (l t i j (h _ a).symm (h _ u).symm z v)
    rintro _ (rfl|rfl)
    · exact e
    exact u
  push Not at y
  exact ⟨i,i,Set.Subset.antisymm (fun t a => Or.inl (y _ a))
    (by rintro _ (rfl|rfl) <;> exact e)⟩

theorem shared_span (κ : Replace.Packet F) (i j : Fin n) (m : ℕ) :
    shared κ i j 0 m ≤ partialSpan κ i.val m := by
  rw [partialSpan,Nat.cast_sum]
  apply sum_le_sum
  intro k _
  rw [amountAt,zero_add]
  split
  next g => rw [ite_eq_left (show (κ.2.1.2 k).2.2.2.2 i.val = true from g.1)]
  exact Nat.cast_nonneg _

theorem nested (u : Route F n Y) (q : ∀ t < m, Row u color t)
    (w : k ≤ o) (e : o < m)
    (a : i ∈ u.zone k) (b : j ∈ u.zone k) (h : i ∈ u.zone o) :
    j ∈ u.zone o := by
  rcases eq_or_lt_of_le w with rfl|z
  · exact b
  refine (q _ e).closed _ _ ?_ h
  suffices ∀ t, k < t → t ≤ o → u.owner t i = u.owner t j from this o z le_rfl
  intro t g l
  induction t with
  | zero => omega
  | succ t ih =>
    apply ((q t (by omega)).join _ _).mpr
    by_cases v : k = t
    · subst t;exact .inr ⟨a,b⟩
    exact .inl (ih (by omega) (by omega))

end NR15.Radius
