import NR15.Flag.RTFilter
import NR15.Tier.XrWhole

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


open Wedge.Spin.Fold
variable {a₀ b₀ : Slip F (Fin n)} {xs ys : List (Slip F (Fin n))}
  {S A : Finset (Fin n)} {g t h : ℤ}
open NR15.Coat

variable {Y' : Type} {u' : Route F n Y'} {κ' : Replace.Packet F}

theorem retie_price (b : k < κ.1) (fees : Mem ℤ) :
    beginAt (orderTag n (Retie.next n κ fees)) k = beginAt (orderTag n κ) k := by
  let x := Retie.job n κ fees
  have h : k < x.count := b
  have q : x.spent k = 0 := by
    rw [Postorder.Job.spent]
    generalize x.width = l
    induction l with
    | zero => rfl
    | succ l ih =>
      rw [scan]
      change _ + (if false && _ then _ else _) = _
      simp [ih]
  change (x.newFlags k).2.2.1 = (x.flags k).2.2.1
  rw [Postorder.Job.newFlags,tab_in _ _ h,Postorder.Job.actions,tab_in _ _ h,q,sub_zero]

theorem retie_fewer (w : Quoted u m κ) (z : Quoted u' m κ')
    (x : m = κ.1) (r : κ' = Retie.next n κ fees) (e : Matches u u' color m) :
    hits u' m i S A g t = hits u m i S A g t := by
  have a : ∀ j ≤ m, crown u' m i j = crown u m i j := by
    intro j b
    rw [crown,crown,e.height le_rfl,e.height b]
  ext k
  rw [hits_mem,hits_mem]
  by_cases b : k < m
  · have j : front u' m i k = front u m i k := by
      rw [front,front,← z.price _ b,← w.price _ b,r,
        retie_price (b.trans_eq x),a _ b.le]
    rw [e.zone _ b,e.width _ b,j,a _ b]
  simp [b]

theorem rebound (w : Quoted u m κ) (z : Quoted u' m κ')
    (x : m = κ.1) (r : κ' = Retie.next n κ fees) (e : Matches u u' color m)
    (v : Bounded (targets u m i S A g) (interval u m i) h) :
    Bounded (targets u' m i S A g) (interval u' m i) h := by
  intro B
  change ∑ t ∈ B, ((hits u' m i S A g t).card:ℤ) ≤ _
  simp_rw [retie_fewer w z x r e]
  exact v B


end NR15.Flag.RT
