import NR15.Tier.SwRebound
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

variable {t t' u₁ : ℤ} {Q : Fin n → ℤ}
local notation "q₀" => evalAt n (Prod.snd (Prod.fst (Prod.fst (Prod.fst z))))

theorem sharp_reb_step {P' : Fin n → ℤ} (fr : Frame d P u₁ K x A z t G)
    (h : Rebound P' q₀ d t l G) (p : 0 ≤ t)
    (a : Separated d P K) (b : Timed d P u₁ x)
    (w : Look A z P₀) :
    Rebound P' (evalAt n (hopBack z).1.1.1.2) d (t+elapsed z) l (TickMatrix w*G) := by
  have iso := fr.isolated a b
  have q := actual_event w fr.price fr.linked fr.contacts
  have v := fr.route.control a b
  rw [TickMatrix,Matrix.mul_assoc,peel_price w]
  have c := unfold_carries w.peel
  have d₁ : Repair.Carries w.price w.price (unfoldRows w.parts w.peel.coeff) := by
    rw [← show evalAt n (climb z).1.1.1.2 = w.price from w.priced];exact c
  apply reb_peel _ d₁
  refine reb_slide h p v.1.localize (q.still iso).1 ?_ q.elapsed ?_
  · intro i j g
    rcases slide_cases w.guide g with rfl|⟨a₀,rfl,_⟩
    · exact le_rfl
    exact (w.shear_tie i a₀).le
  intro i
  rw [Look.price,Guide.advance,Guide.velocity]
  by_cases y : t < d i
  · have f := actual_tight B z.1.1 fr.price
    have l : Whole (startHubs A z.1.1) d t := fr.linked.whole
    have k := f.dark l (fr.contacts.isolated iso) w.guide y
    rw [ite_eq_right (w.guide.still k),ite_eq_left k,ite_eq_left y,mul_zero]
  rw [ite_eq_right y]
  split_ifs <;> simp only [mul_neg,mul_one,mul_zero] <;> omega

end NR15.Radius

