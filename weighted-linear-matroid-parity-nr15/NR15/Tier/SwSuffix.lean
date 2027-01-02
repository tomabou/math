import NR15.Tier.SwDuring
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

local notation "d₀" => Route.delay r₀ o b
local notation "J₀" => Uncut.change (adjusted s d₀ k₀ u₀) (Route.basis r₀ o)
open Skew.Hubs Phys.Reader.Collect Roll
variable {U H : Type} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {P₀ : H → FamilyOut F (Fin n)}

variable {t : ℤ}
local notation "L₀" => Route.now r₀ o b
local notation "a₀" => Route.price r₀ o s
local notation "D₀" => exiting G s u₀
local notation "P₁" => Route.price r₀ (o+b)
local notation "Δ" => slack y.rows π init

local notation "q₀" => evalAt n (Prod.snd (Prod.fst (Prod.fst (Prod.fst z))))
local notation "Lx" => Route.zone r₀ o
local notation "old" => Route.owner r₀ o
local notation "P₀₀" => Route.price r₀ o
local notation "K₀" => adjusted s d₀ k₀ u₀
variable {w : Look A z P₀}

theorem Prior.suffix (h : Prior τ y r π J H₀ (o+b) β T A₀)
    (g : Segment r₀ color o b s)
    (u : s ∈ Y₀) (v : j ∉ Y₀) :
    2 * (L₀ - d₀ j) ≤ radius Y₀ β := by
  have z := shared_lower h.tape.taped u v
  rw [h.nodes,shared_join,zero_add] at z
  have q (k : ℕ) (e : k ≤ b) :
      (r₀).now o k - d₀ j ≤ shared y.tape s j o k := by
    induction k with
    | zero =>
      rw [Route.now_zero,shared,range_zero,sum_empty]
      have d := (r₀).now_nonneg o ((r₀).first o b j)
      unfold Route.delay;omega
    | succ k ih =>
      rw [Route.now_next,shared,sum_range_succ,← shared]
      by_cases r : (r₀).first o b j ≤ k
      · have a := ih (by omega)
        have m : amountAt y.tape s j (o+k) = ((r₀).dur (o+k):ℤ) :=
          ite_eq_left ⟨g.holding (by omega),(g.in_zone (by omega)).mpr r⟩
        rw [m];omega
      have a : (r₀).now o (k+1) ≤ d₀ j := (r₀).now_mono _ (by omega)
      rw [← Route.now_next]
      exact (sub_nonpos.mpr a).trans (add_nonneg
        (sum_nonneg (fun _ _ => by rw [amountAt];split <;>simp))
        (by rw [amountAt];split <;>simp))
  have a : 0 ≤ shared y.tape s j 0 o :=
    sum_nonneg (fun _ _ => by rw [amountAt];split <;>simp)
  have := q b le_rfl
  omega

end NR15.Radius
