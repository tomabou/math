import NR15.Root.MdEnvelope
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
  {n d N H Q b k l a t q s u v r z x y : ℕ} [NeZero n]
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

variable {U : Frame F} {c₀ : Mem Bool}

structure Complete (κ : Replace.Packet F) (pick : ℕ → Prop) (K : Matrix (Fin n) (Fin n) F)
    (χ : Fin n → Bool) (L : Layers) (k : ℕ) (U : Frame F) : Prop where
  alt : Alt K
  current : ∀ i j : Fin n, χ i = true → Shared κ pick i j →
    U.1 i.val j.val = through κ pick K (runAt L k) i j
  stored : ∀ i j t, χ i = true → Meeting κ pick i j t → t < runAt L k →
    U.2.2 i.val j.val = true ∧ U.2.1 i.val j.val = through κ pick K t i j
  empty : ∀ i j t, χ i = true → Meeting κ pick i j t → runAt L k ≤ t →
    U.2.2 i.val j.val = false

def blank (R : Grid F) : Frame F := (R,fun _ _ => 0,fun _ _ => false)
theorem opening {R : Grid F} (w : Match.Lined χ K R) (v : Alt K) :
    Complete κ pick K χ L 0 (blank R) := by
  refine ⟨v,?_,?_,fun _ _ _ _ _ _ => rfl⟩
  · intro i j e _
    rw [runAt,ite_eq_left rfl,start_at]
    exact w i j e
  intro i j t e h y
  rw [runAt,ite_eq_left rfl] at y
  omega

namespace Complete
variable (u₀ : Complete κ pick K χ L k U)
  (z₀ : Partition D pick L) (h : Raw n χ κ D p₀)
include u₀ z₀ h

local notation "piv" => tip (hi₀ k)
local notation "A₀" => through κ pick K (runAt L k)
local notation "ω" => window κ p₀ L k

theorem form (w : k < L.1) (r : χ i = true) (v : Shared κ pick i j)
    (a : F) (b : F) (x : a ≠ 0 → u₂ k i ≠ 0) (_y : b ≠ 0 → u₂ k j ≠ 0)
    (g : ∀ t < κ.1, m t = true ↔ pick t)
    (d : i ∈ zone (crown κ m L k)) (e : j ∈ zone (crown κ m L k)) :
    U.1 i.val j.val - a * U.1 (pointAt (ω)) j.val - b * U.1 i.val (pointAt (ω)) =
      changed (A₀) (piv) i j a b := by
  have f := z₀.envelope h g w
  have t := f.above (h.proper (z₀.bound h w)).pivot
  have a₀ : a * U.1 (piv).val j.val = a * A₀ (piv) j := by
    by_cases l : a = 0
    · simp [l]
    have q := (z₀.proper h w).color _ (x l)
    rw [pivot w, r] at q
    exact congrArg (a*·) (u₀.current _ _ q.symm ⟨_,f.bound,f.chosen,t,e⟩)
  have b₀ := u₀.current _ _ r ⟨_,f.bound,f.chosen,d,t⟩
  rw [u₀.current i j r v,z₀.point_eq h w,a₀,b₀]
  rfl

variable (g : ∀ t < κ.1, m t = true ↔ pick t)
  (c : ∀ i : Fin n, c₀ i.val = χ i) (w : k < L.1)
include g c w
local notation "top" => crown κ m L k
local notation "now" => proceed n κ p₀ L c₀ m k U
local notation "out" => mixed U κ p₀ L k c₀ m i j

theorem update (r : χ i = true) (v : Shared κ pick i j) :
    (now).1 i.val j.val = through κ pick K (runAt L (k+1)) i j := by
  change (peek (now) i.val j.val).1 = _
  rw [proceeded,z₀.post h w u₀.alt,mixed,c,r,Bool.true_and]
  split
  next x =>
    obtain ⟨s,t⟩ := (Bool.and_eq_true ..).mp x
    change U.1 i.val j.val - valueAt (ω) n i.val * U.1 (pointAt (ω)) j.val -
      valueAt (ω) n j.val * U.1 i.val (pointAt (ω)) = _
    rw [z₀.coeff h w,z₀.coeff h w]
    exact u₀.form z₀ h w r v _ _ id id g s t
  next x =>
    have f : ¬(i ∈ zone (hi₀ k) ∨ j ∈ zone (hi₀ k)) :=
      fun y => x ((Bool.and_eq_true ..).mpr ((z₀.envelope h g w).contains i j v y))
    have e (l : Fin n) (b : l ∉ zone (hi₀ k)) : u₂ k l = 0 := by
      by_contra a
      have u := (z₀.proper h w).inside _ a
      rw [Hull.mask w] at u
      exact b u
    rw [changed,e i (fun a => f (.inl a)),e j (fun a => f (.inr a))]
    simp only [zero_mul,sub_zero]
    exact u₀.current _ _ r v

theorem remember (r : χ i = true) (v : Meeting κ pick i j t)
    (a : t < runAt L (k+1)) :
    (now).2.2 i.val j.val = true ∧ (now).2.1 i.val j.val = through κ pick K t i j := by
  change (peek (now) i.val j.val).2.2 = true ∧ (peek (now) i.val j.val).2.1 = _
  rw [proceeded,mixed,c,r,Bool.true_and]
  by_cases x : t < runAt L k
  · obtain ⟨q,l⟩ := u₀.stored _ _ _ r v x
    split <;> simp [peek,writeCell,q,l]
  have y : lo₀ k ≤ t := by
    obtain ⟨l,b,z,u⟩ := z₀.covers h v.bound v.chosen
    rcases lt_trichotomy k l with d|d|d
    · exact ((z₀.nonempty _ w).trans ((z₀.ordered h d b).le.trans z))
    · exact d.symm ▸ z
    have e : k ≠ 0 := by omega
    rw [runAt,ite_eq_right e] at x
    have t : hi₀ l ≤ hi₀ (k-1) := by
      rcases (Nat.le_sub_one_of_lt d).eq_or_lt with t|t
      · rw [t]
      exact (z₀.ordered h t (by omega)).le.trans (z₀.nonempty _ (by omega))
    omega
  have b : t ≤ hi₀ k := by
    simpa only [runAt,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,Nat.lt_succ_iff] using a
  have s := (z₀.intervals h w y b le_rfl).2
  have e := (z₀.envelope h g w).above
  have d := e (s v.left)
  have f := e (s v.right)
  have q : together (ω) i.val j.val = true :=
    (Bool.and_eq_true ..).mpr ⟨s v.left,s v.right⟩
  have hd : places κ (top) i.val && places κ (top) j.val := (Bool.and_eq_true ..).mpr ⟨d,f⟩
  rw [ite_eq_left hd]
  unfold writeCell
  simp only [q,u₀.empty _ _ _ r v (le_of_not_gt x),Bool.false_eq_true,ite_false,Bool.false_or,
    true_and]
  rw [z₀.forecast h w,z₀.forecast h w,z₀.contact h w y (Nat.le_succ_of_le b) u₀.alt,
    z₀.old_first h w y b v.left v.right v.first,
    z₀.old_first h w y b v.right v.left (fun _ a b c d => v.first _ a b d c)]
  apply u₀.form z₀ h w r v.shared _ _ _ _ g d f
  · intro a b
    exact a (by simp [earlyRow,b])
  intro a b
  exact a (by simp [earlyRow,b])

theorem wait (r : χ i = true) (v : Meeting κ pick i j t)
    (a : runAt L (k+1) ≤ t) : (now).2.2 i.val j.val = false := by
  have p := (z₀.span h w).2
  have x := ((z₀.span h w).1.trans (z₀.nonempty _ w)).trans ((p.trans_le a).le)
  have y : together (ω) i.val j.val = false := Bool.eq_false_iff.mpr fun u => by
    obtain ⟨d,e⟩ := (Bool.and_eq_true ..).mp u
    exact v.first _ (p.trans_le a) (z₀.last w).2.2 d e
  change (peek (now) i.val j.val).2.2 = false
  rw [proceeded,mixed]
  split <;> simp [peek,writeCell,y,u₀.empty _ _ _ r v x]

theorem progress : Complete κ pick K χ L (k+1) (now) :=
  ⟨u₀.alt,fun _ _ r v => u₀.update z₀ h g c w r v,
    fun _ _ _ r v a => u₀.remember z₀ h g c w r v a,
    fun _ _ _ r v a => u₀.wait z₀ h g c w r v a⟩

end Complete

end NR15.Root.Slice
