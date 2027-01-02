import NR15.Gross.Weight
import NR15.Cliff.Amount
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Bay



open NR53 NR53.Phys NR53.Front NR53.Branched NR53.Branched.Restart
open NR53.Substitute.Pool NR15.Flag NR15.Tier NR15.Tier.Market NR15.Cedar Finset
open NR15.Root.High NR15.Flag.Aux.Epoch
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Digit.Stage F} {s y : Digit.Frame F} {u : Ordinary.Answer}
  {b m n h k N M D G H Q g j c : ℕ} {o : Root.Output} {grid : Grid F}
open NR15.Pier NR15.Pier.Item NR15.Root.High.Glide
open NR53.Phys.Reader NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR53.Branched.Rescan.Renew NR53.Wedge NR53.Phase
open NR15.Bay NR53.Repair.Actual.Forest NR53.Phys.Uncut
variable {x : Attempt F c} {Y : Type} {a : I → Y} {T : I → ℝ} {E : I → ℕ}
  {X : I → Attempt F c} {A : ∀ i, Return δ k (X i)}
variable {B : I → Mem ℕ} {U : I → ℕ}

open NR15.Boat NR15.Root.High.Logbook
variable {q : Run x} {a : Return δ k x} {key : Mem ℕ} {fare : ℕ}


open NR15.Shore NR15.Tangent
set_option maxHeartbeats 480000
set_option quotPrecheck false
open NR53.Phys.Bands NR53.Wedge.Spin NR15.Canopy NR53.Branched.Refill

open NR15.Bluff NR15.Jet
local notation "wo" => wide₀ x
local notation "wn" => wide₁ x
local notation "where₀" => tree₀ x
local notation "arr" => peeled x
local notation "pay₀" => Review.tollAt a.q.u.owner a.q.z.hit
local notation "P₀" => Old.area wo (peeled x)
variable {i j : Fin (wide₁ x)} {l : ℕ}

local notation "N₀" => Root.High.wide (t₁ x)
local notation "R₀" => Root.High.high (t₁ x)
local notation "h₁" => NR15.Flag.Aux.Epoch.radius (Root.High.size (t₁ x))
local notation "P₁" => scale₁ x
local notation "cap₁" => (fun i : Fin wn => key i.val)
local notation "g₁" => Prod.fst (Prod.snd (Run.out (Return.q a)))
local notation "h₂" => Prod.fst (Prod.snd (Return.board a))

variable {K : Grid F}

local notation "stg" => t₁ x
local notation "dims" => Root.High.size (t₁ x)
local notation "N₁" => total (Root.High.size (t₁ x))
local notation "R₁" => NR15.Flag.Aux.Epoch.rank (Root.High.size (t₁ x))
local notation "L₁" => logFactor (total (Root.High.size (t₁ x)))
local notation "j₁" => turn₁ x
local notation "m₁" => Attempt.count x
local notation "term₀" => NR15.Flag.Aux.Epoch.unit δ k (Root.High.size (t₁ x))
local notation "load₀" => Root.High.Body.load (Attempt.v x)
variable {l : ℕ}
local notation "bas" => Gross.area N₁ R₁ h₁ m₁
local notation "N'" => total (Root.High.size t)
local notation "R'" => NR15.Flag.Aux.Epoch.rank (Root.High.size t)
local notation "H'" => NR15.Flag.Aux.Epoch.radius (Root.High.size t)


theorem prof (t : Digit.Stage F) :
    Gross.Scale (total (Root.High.size t)) (NR15.Flag.Aux.Epoch.rank (Root.High.size t))
      (NR15.Flag.Aux.Epoch.radius (Root.High.size t)) := by
  refine ⟨Nat.mul_pos (h₀_pos t) (stretch_pos t),?_,(Root.High.sized t).rows⟩
  change 384*(h₀ t*stretch t)*(384*(h₀ t*stretch t)) ≤ Root.High.high t*(stretch t)^2
  have q : 147456*(h₀ t)^2 ≤ Root.High.high t := by
    unfold Root.High.high;have := h₀_upper t;omega
  exact (le_of_eq (by ring : 384*(h₀ t*stretch t)*(384*(h₀ t*stretch t)) =
    147456*(h₀ t)^2*(stretch t)^2)).trans (Nat.mul_le_mul_right _ q)

theorem data_size (z : Digit.Stored t.array.matrix t.charge (t.read s) s) :
    Digit.width s ≤ N' ∧ Digit.height s ≤ R' := by
  have g : Digit.width s ≤ 2*(t.pairs+t.rows) := z.span
  have y : Digit.height s ≤ 2*t.rows := z.rows
  exact ⟨g.trans (le_trans (by unfold Root.High.wide;omega) (wide_total t)),
    y.trans (le_trans (by unfold Root.High.high;omega) (high_rank t))⟩

theorem weight_max (z : Digit.Stored t.array.matrix t.charge (t.read s) s) (b : ℕ) :
    Mouth.mass (Glide.scale t s b) (Set.univ : Set (Fin (Digit.width s))) ≤ 3*N'*R' := by
  obtain ⟨v,g⟩ := data_size z
  let p := Glide.scale t s b
  have t₀ : Mouth.mass p (Set.univ : Set (Fin (Digit.width s))) =
      ∑ i : Fin (Digit.width s), Mouth.value p i.val := by
    unfold Mouth.mass
    congr 1
    ext; simp
  rw [t₀]
  apply (Cliff.entire (p:=p)).trans
  change Root.High.wide t * Digit.height s + 2*Root.High.high t*Digit.width s ≤ _
  have h := Nat.add_le_add (Nat.mul_le_mul (wide_total t) g)
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (high_rank t)) v)
  exact h.trans (by apply le_of_eq;ring)

theorem reach_high (x : Attempt F c) :
    NR15.Flag.Aux.Epoch.rank (Root.High.size (t₁ x)) * reach₁ x ≤
      3 * total (Root.High.size (t₁ x)) * NR15.Flag.Aux.Epoch.radius (Root.High.size (t₁ x)) := by
  have b := Pier.reach_bound (t₁ x) (turn₁ x)
  have h := Root.High.radius_le (t₁ x) (j:=turn₁ x) x.room
  have p := (prof (t₁ x)).pos
  have r := b.trans (Nat.mul_le_mul_left _ (show threshold (t₁ x) (turn₁ x) + 2 ≤
    3 * NR15.Flag.Aux.Epoch.radius (Root.High.size (t₁ x)) by omega))
  have w := Nat.mul_le_mul_right ((stretch (t₁ x))^2) r
  unfold Root.High.size NR15.Flag.Aux.Epoch.rank NR15.Flag.Aux.Epoch.total
  unfold reach₁
  exact (le_of_eq (mul_right_comm ..)).trans (w.trans_eq (by simp only [NR15.Flag.Aux.Epoch.radius,Root.High.size];ring))


end NR15.Bay
