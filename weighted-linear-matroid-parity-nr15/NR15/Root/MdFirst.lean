import NR15.Root.MdSlice
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Slice
open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u v r z x y : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}
local notation "Γ" => orderTag n κ
local notation "zone" => Old.area n κ
local notation "tip" => Old.pin n κ
variable {χ : Fin n → Bool} {pick : ℕ → Prop} {L : Layers}
local notation "fin" => Runs.tip D
local notation "src" => block L
local notation "lo₀" => start L
local notation "hi₀" => stop L

local notation "φ" => compact n κ L p₀
local notation "Λ" => orderTag n (compact n κ L p₀)
local notation "place" => Old.area n (compact n κ L p₀)
local notation "ax" => Old.pin n (compact n κ L p₀)
local notation "u₁" => Old.delta n κ
local notation "u₂" => Old.delta n (compact n κ L p₀)
local notation "slot" => lengthAt (orderTag n (compact n κ L p₀))
local notation "begin₀" => beginAt (orderTag n (compact n κ L p₀))


local notation "loc" => address n L p₀

variable {p : Fin n}


def through (κ : Replace.Packet F) (pick : ℕ → Prop) (K : Matrix (Fin n) (Fin n) F)
    (t : ℕ) := Repair.transport (chain (Reel.step n κ) pick t)⁻¹ K

def runAt (L : Layers) (k : ℕ) := if k = 0 then 0 else Hull.stop L (k-1)+1

def oldRow (κ : Replace.Packet F) (L : Layers) (p₀ : Mem ℕ) (k : ℕ) (i : Fin n)
    (t : ℕ) :=
  if address n L p₀ k i.val < t then Old.delta n (compact n κ L p₀) k i else 0

def earlyRow (κ : Replace.Packet F) (L : Layers) (p₀ : Mem ℕ) (k : ℕ) (i j : Fin n) :=
  if j ∈ Old.area n κ (address n L p₀ k i.val) then 0
  else Old.delta n (compact n κ L p₀) k i

def changed (K : Matrix (Fin n) (Fin n) F) (p i j : Fin n) (a b : F) :=
  K i j - a * K p j - b * K i p

theorem start_at (κ : Replace.Packet F) (pick : ℕ → Prop)
    (K : Matrix (Fin n) (Fin n) F) : through κ pick K 0 = K := by
  simp only [through,Filtered.empty,inv_one,transport_one]

theorem through_alt (a : Alt K) (κ : Replace.Packet F) (pick : ℕ → Prop) (k) :
    Alt (through κ pick K k) := transport_alt _ a

theorem through_step (h : Raw n χ κ D p₀) (a : Alt K)
    (e : t < κ.1) (v : pick t) (i j : Fin n) :
    through κ pick K (t+1) i j =
      changed (through κ pick K t) (tip t) i j (u₁ t i) (u₁ t j) := by
  have d := (through_alt a κ pick t).diagonal (tip t)
  rw [through,taken v,Matrix.mul_inv_rev,← transport_comp,Reel.step,
    invert_change (h.proper e).diag,change_contact]
  unfold changed
  unfold through at d ⊢
  rw [d]
  simp only [Pi.neg_apply,mul_zero,add_zero]
  ring

theorem hold (κ : Replace.Packet F) (K : Matrix (Fin n) (Fin n) F)
    (e : b ≤ t) (v : ∀ k, b ≤ k → k < t → ¬ pick k) :
    through κ pick K t = through κ pick K b := by
  induction t,e using Nat.le_induction with
  | base => rfl
  | succ t e ih =>
    rw [through,skipped (v t e (Nat.lt_succ_self _))]
    exact ih (fun k r a => v k r (a.trans (Nat.lt_succ_self t)))

namespace Partition
variable (z₀ : Partition D pick L) (h : Raw n χ κ D p₀)
include z₀ h

theorem span (w : k < L.1) : runAt L k ≤ lo₀ k ∧ hi₀ k < runAt L (k+1) := by
  rw [runAt,runAt]
  simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,Nat.lt_succ_self,and_true]
  split
  · exact Nat.zero_le _
  next v => exact z₀.ordered h (Nat.sub_lt (Nat.pos_of_ne_zero v) Nat.zero_lt_one) w

theorem initial (w : k < L.1) (K : Matrix (Fin n) (Fin n) F) :
    through κ pick K (lo₀ k) = through κ pick K (runAt L k) := by
  apply hold κ K (z₀.span h w).1
  intro t e v f
  obtain ⟨l,b,c,d⟩ := z₀.covers h (v.trans ((z₀.nonempty _ w).trans_lt (z₀.bound h w))) f
  rcases lt_trichotomy l k with x|x|x
  · have y : k ≠ 0 := by omega
    rw [runAt,ite_eq_right y] at e
    have z : hi₀ l ≤ hi₀ (k-1) := by
      rcases (Nat.le_sub_one_of_lt x).eq_or_lt with r|r
      · rw [r]
      exact (z₀.ordered h r (by omega)).le.trans (z₀.nonempty _ (by omega))
    omega
  · subst l;omega
  exact ((z₀.ordered h x b).not_ge (c.trans (v.le.trans (z₀.nonempty _ w)))).elim

theorem in_use (w : k < L.1) (b : lo₀ k ≤ t) (e : t ≤ hi₀ k) : pick t :=
  ((z₀.exact _ w _).mp ⟨b,e⟩).2.2

theorem old_zero (w : k < L.1) (i : Fin n) : oldRow κ L p₀ k i (lo₀ k) = 0 := by
  unfold oldRow
  split
  next e => exact Classical.byContradiction (fun r => e.not_ge (z₀.present h w r).1)
  rfl

theorem old_all (w : k < L.1) (i : Fin n) :
    oldRow κ L p₀ k i (hi₀ k+1) = u₂ k i := by
  unfold oldRow
  split
  · rfl
  next e => exact Eq.symm (Classical.byContradiction
    (fun r => e (Nat.lt_succ_of_le (z₀.present h w r).2.1)))

theorem old_pin (w : k < L.1) (t) : oldRow κ L p₀ k (tip (hi₀ k)) t = 0 := by
  have d := (z₀.proper h w).diag
  rw [pivot w] at d
  simp [oldRow,d]

theorem old_step (w : k < L.1) (a : lo₀ k ≤ t) (b : t ≤ hi₀ k) (i : Fin n) :
    oldRow κ L p₀ k i (t+1) = oldRow κ L p₀ k i t + u₁ t i := by
  unfold oldRow
  by_cases z : loc k i.val = t
  · rw [z,ite_eq_left (Nat.lt_succ_self _),ite_eq_right (lt_irrefl t),zero_add]
    by_cases e : i = tip (hi₀ k)
    · subst i
      have q := (z₀.proper h w).diag
      have d := (h.proper (b.trans_lt (z₀.bound h w))).diag
      rw [z₀.pin h w a b] at d
      rw [pivot w] at q
      rw [q,d]
    rw [z₀.source_eq h w i e,z,ite_eq_left ⟨a,b⟩,z₀.datum h w a b e]
  have y : u₁ t i = 0 := Classical.byContradiction (fun u => z (z₀.located h w a b u))
  rw [y,add_zero]
  split <;> split <;> first | rfl | omega

theorem contact (w : k < L.1) (a : lo₀ k ≤ t) (b : t ≤ hi₀ k+1) (v : Alt K) :
    ∀ i j, through κ pick K t i j =
      changed (through κ pick K (runAt L k)) (tip (hi₀ k)) i j
        (oldRow κ L p₀ k i t) (oldRow κ L p₀ k j t) := by
  induction t,a using Nat.le_induction with
  | base =>
    intro i j
    rw [z₀.initial h w,changed,z₀.old_zero h w,z₀.old_zero h w]
    simp
  | succ t a ih =>
    intro i j
    have x : t ≤ hi₀ k := Nat.le_of_succ_le_succ b
    have y := ih (Nat.le_succ_of_le x)
    have z := (through_alt v κ pick (runAt L k)).diagonal (tip (hi₀ k))
    rw [through_step h v (x.trans_lt (z₀.bound h w)) (z₀.in_use h w a x),
      z₀.pin h w a x,z₀.old_step h w a x,z₀.old_step h w a x]
    simp only [changed,y,z₀.old_pin h w,z]
    ring

theorem post (w : k < L.1) (v : Alt K) (i j : Fin n) :
    through κ pick K (runAt L (k+1)) i j =
      changed (through κ pick K (runAt L k)) (tip (hi₀ k)) i j (u₂ k i) (u₂ k j) := by
  have e := z₀.contact h w ((z₀.nonempty _ w).trans (Nat.le_succ _)) le_rfl v i j
  rw [z₀.old_all h w,z₀.old_all h w] at e
  simpa only [runAt,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel] using e

theorem old_first (w : k < L.1) (a : lo₀ k ≤ t) (b : t ≤ hi₀ k)
    (u : i ∈ zone t) (v : j ∈ zone t)
    (f : ∀ s, s < t → pick s → i ∈ zone s → j ∉ zone s) :
    oldRow κ L p₀ k i t = earlyRow κ L p₀ k i j := by
  by_cases z : u₂ k i = 0
  · simp [oldRow,earlyRow,z]
  obtain ⟨c,d,x⟩ := z₀.present h w z
  have y := (h.proper (d.trans_lt (z₀.bound h w))).inside i (x.trans_ne z)
  unfold oldRow earlyRow
  split
  next e => rw [ite_eq_right (f _ e (z₀.in_use h w c d) y)]
  next e => rw [ite_eq_left ((z₀.intervals h w a (le_of_not_gt e) d).2 v)]

end Partition

end NR15.Root.Slice
