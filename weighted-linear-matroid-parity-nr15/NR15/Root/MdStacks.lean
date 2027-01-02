import NR15.Root.MdExtraction
import NR15.Tier.YaMerge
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

open NR53.Nested
variable {b₀ : Mem Bool} {R : Grid F}

variable {above below all : ℕ → Prop}

theorem Raw.commute (h : Raw n χ κ D p₀)
    (a : k < κ.1) (b : l < κ.1) (p : Disjoint (zone k) (zone l)) :
    Commute (Reel.step n κ k) (Reel.step n κ l) := by
  have x : u₁ l (tip k) = 0 := Classical.byContradiction fun m =>
    Set.disjoint_left.mp p (h.proper a).pivot ((h.proper b).inside _ m)
  have y : u₁ k (tip l) = 0 := Classical.byContradiction fun m =>
    Set.disjoint_left.mp p ((h.proper a).inside _ m) (h.proper b).pivot
  have f (s : Fin n) (w : Fin n → F) (i : Fin n) (v : Fin n → F) (e : v s = 0) :
      changeAt s w * changeAt i v = changeAt s w + vecMulVec v (Pi.single i 1) := by
    rw [show changeAt i v = 1 + vecMulVec v (Pi.single i 1) from rfl,Matrix.mul_add,
      Matrix.mul_one,Matrix.mul_vecMulVec,fixed_column _ _ e]
  change changeAt _ _ * changeAt _ _ = changeAt _ _ * changeAt _ _
  rw [f _ _ _ _ x,f _ _ _ _ y,changeAt,changeAt,add_right_comm]

/-- Lower and upper parts of a postorder sequence. -/
structure Stacks (n : ℕ) (κ : Replace.Packet F) (below above all : ℕ → Prop) : Prop where
  covers : ∀ k < κ.1, all k ↔ below k ∨ above k
  separate : ∀ k < κ.1, above k → ∀ l < κ.1, below l → ¬ Old.area n κ k ⊆ Old.area n κ l

namespace Stacks
variable (z₀ : Stacks n κ below above all) (h : Raw n χ κ D p₀)
include z₀ h

theorem isolated (a : k < l) (b : l < κ.1) (x : above k) (y : below l) :
    Disjoint (zone l) (zone k) :=
  (h.ordered.monotone _ _ a b).resolve_left (z₀.separate _ (a.trans b) x _ b y)

theorem split (e : t ≤ κ.1) :
    chain (Reel.step n κ) all t =
    chain (Reel.step n κ) below t * chain (Reel.step n κ) above t := by
  rw [Filtered.partition _ _ above]
  · congr 1
    apply Filtered.same
    intro k y
    have b := y.trans_le e
    rw [z₀.covers k b]
    exact ⟨fun q => q.1.resolve_right q.2,
      fun q => ⟨.inl q,fun j => z₀.separate _ b j _ b q subset_rfl⟩⟩
  · intro k a b c l g o
    have q := a.trans_le e
    exact h.commute q (g.trans q) (z₀.isolated h g q o (((z₀.covers k q).mp b).resolve_right c))
  exact fun k a j => (z₀.covers k (a.trans_le e)).mpr (.inr j)

theorem transport (e : t ≤ κ.1) :
    through κ all K t = through κ above (through κ below K t) t := by
  rw [through,z₀.split h e,Matrix.mul_inv_rev,← transport_comp];rfl

theorem entry (e : t < κ.1) (a : below t) (r : Alt K) (x : i ∈ zone t) (y : j ∈ zone t) :
    through κ all K t i j = through κ below K t i j := by
  rw [z₀.transport h e.le]
  generalize d : through κ below K t = B
  have d₀ : Alt B := d ▸ through_alt r _ _ _
  suffices ∀ k ≤ t, through κ above B k i j = B i j from this _ le_rfl
  intro k
  induction k with
  | zero => intro; rw [start_at]
  | succ k ih =>
    intro u
    have b : k < κ.1 := lt_trans u e
    by_cases g : above k
    · have f (p : Fin n) (q : p ∈ zone t) : u₁ k p = 0 :=
        Classical.byContradiction fun o => Set.disjoint_left.mp
          (z₀.isolated h u e g a) q ((h.proper b).inside _ o)
      rw [through_step h d₀ b g,changed,f _ x,f _ y,ih (Nat.le_of_succ_le u)]
      simp
    rw [through,skipped g]
    exact ih (Nat.le_of_succ_le u)

end Stacks

theorem agree_in (h : Raw n χ κ D p₀) (a : Alt K) (b : Alt B)
    (e : t < κ.1) (y : ∀ i ∈ zone t, ∀ j ∈ zone t, K i j = B i j)
    (k : ℕ) (r : k ≤ t) (x : i ∈ zone t) (z : j ∈ zone t) :
    through κ pick K k i j = through κ pick B k i j := by
  induction k generalizing i j with
  | zero => simpa only [start_at] using y i x j z
  | succ k ih =>
    have l : k < t := r
    have f := l.trans e
    have d := Nat.le_of_succ_le r
    by_cases g : pick k
    · rw [through_step h a f g,through_step h b f g,changed,changed,ih d x z]
      have w (p : Fin n) (o : p ∈ zone t) (q : u₁ k p ≠ 0) : tip k ∈ zone t :=
        h.nested l.le e ((h.proper f).inside _ q) o (h.proper f).pivot
      congr 1
      · congr 1
        by_cases q : u₁ k i = 0
        · simp [q]
        rw [ih d (w _ x q) z]
      by_cases q : u₁ k j = 0
      · simp [q]
      rw [ih d x (w _ z q)]
    rw [through,through,skipped g]
    exact ih d x z

namespace Stacks
variable (z₀ : Stacks n κ below above all) (h : Raw n χ κ D p₀)
include z₀ h

theorem exit (e : t < κ.1) (a : above t) (r : Alt K) (x : i ∈ zone t) (y : j ∈ zone t) :
    through κ all K t i j = through κ above (through κ below K κ.1) t i j := by
  rw [z₀.transport h e.le]
  apply agree_in h (through_alt r _ _ _) (through_alt r _ _ _) e _ _ le_rfl x y
  intro i x j y
  suffices ∀ k, t ≤ k → k ≤ κ.1 →
      through κ below K k i j = through κ below K t i j from (this _ e.le le_rfl).symm
  intro k b
  induction k,b using Nat.le_induction with
  | base => intro; rfl
  | succ k b ih =>
    intro u
    have f : k < κ.1 := u
    by_cases g : below k
    · have w (p : Fin n) (q : p ∈ zone t) : u₁ k p = 0 :=
        Classical.byContradiction fun o => z₀.separate _ e a _ f g
          (h.nested b f q ((h.proper f).inside _ o))
      rw [through_step h r f g,changed,w _ x,w _ y,ih f.le]
      simp
    rw [through,skipped g]
    exact ih f.le

end Stacks

end NR15.Root.Slice
