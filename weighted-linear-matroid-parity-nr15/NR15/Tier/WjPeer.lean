import NR15.Tier.WjSpan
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

theorem peer (c : Old.Scene τ y r α p init J C W cuts H₀)
    (v : Wide n y.tape) (u : m ≤ y.count)
    (i : Fin n) :
    (r₀).tall m i = 0 ∨
      ∃ j, Recording.label τ i ≠ Recording.label τ j ∧ shared y.tape i j 0 m = (r₀).tall m i := by
  by_cases t : ∃ k < m, i ∈ area n y.tape k
  · right
    obtain ⟨e,a⟩ := Nat.find_spec t
    obtain ⟨j,b,z⟩ := zero_or_peer v a (lt_of_lt_of_le e u) (Phys.Reader.binary τ)
    refine ⟨j,z,sum_congr rfl ?_⟩
    intro l h
    have hl := mem_range.mp h
    rw [amountAt,zero_add]
    change (if i ∈ area n y.tape l ∧ j ∈ area n y.tape l then _ else _) =
      if i ∈ area n y.tape l then _ else _
    have v₀ : i ∈ area n y.tape l → j ∈ area n y.tape l := fun e₁ =>
      nested (r₀) (fun t e₂ => c.flow.rows t (e₂.trans_le u))
        (Nat.find_min' t ⟨hl,e₁⟩) hl (i:=i) (j:=j) a b e₁
    exact if_congr (and_iff_left_of_imp v₀) rfl rfl
  left
  push Not at t
  exact sum_eq_zero (fun l w => ite_eq_right (t l (mem_range.mp w)))

theorem total_nonneg (h : Route F n Y) (k : ℕ) (i : Fin n) : 0 ≤ h.tall k i := by
  apply sum_nonneg
  intro u _
  split <;> simp

end NR15.Radius
