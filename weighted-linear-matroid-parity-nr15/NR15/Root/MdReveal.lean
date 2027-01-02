import NR15.Root.MdMeasure
import NR15.Root.MdTagTime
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

open NR53.Wedge.Spin.Deferred.Nested.Cut

variable {M : ℕ} {V₀ : Grid F}
local notation "χ₀" => fun i : Fin n => b₀ i.val
local notation "lower" => heavy n κ b₀ (sort N H a)
local notation "upper" => heavy n κ b₀ (sort N H H)
local notation "low" => scaleAt n κ b₀ D (sort N H a)
local notation "high" => scaleAt n κ b₀ D (sort N H H)


def overOnly (l : ℕ) (b c : Mem Bool) := tab false l fun i => b i && !(c i)

def raiseUp (n N H a M : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (b : Mem Bool) (V : Grid F) :=
  let x := tags (scaleAt n κ b D (sort N H a))
  let y := tags (scaleAt n κ b D (sort N H H))
  material n H M b κ D p₀ (overOnly κ.1 x y) false V

def reveal (n N H a M : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (b : Mem Bool) (R V : Grid F) :=
  let y := tags (scaleAt n κ b D (sort N H H))
  observe n κ D p₀ b (Raw.complement κ.1 y) y R (raiseUp n N H a M κ D p₀ b V)

def lowTable (κ : Replace.Packet F) (b : Mem Bool) (N H a : ℕ) (K : Matrix (Fin n) (Fin n) F) :=
  through κ (fun k => ¬heavy n κ b (sort N H a) k) K κ.1

theorem Depth.mono {above : ℕ → Prop} (y : Depth n κ pick t)
    (g : ∀ k < κ.1, above k → pick k) : Depth n κ above t :=
  fun i => le_trans (card_le_card (fun k v => by
    obtain ⟨a,b,d⟩ := mem_filter.mp v
    exact mem_filter.mpr ⟨a,g _ (mem_range.mp a) b,d⟩)) (y i)

/-- The depth bound is required only on non-small nodes. -/
structure Layout (n N H a M : ℕ) [NeZero n] (κ : Replace.Packet F)
    (D : Postorder.Split.Table) (p₀ : Mem ℕ) (b : Mem Bool) : Prop where
  raw : Raw n (fun i => b i.val) κ D p₀
  space : 2*(n+H*H) ≤ N
  few : Compact.Size b n + D.1 + 1 ≤ H*H
  slots : κ.1 ≤ N
  large : 2 ≤ H
  active : 0 < M
  narrow : M ≤ H
  bottom : a ≤ H
  depth : Relaxed n κ (Bands.colors n b) D (heavy n κ b (sort N H a)) (M*M)

namespace Layout
open NR15.Flag
variable (z₀ : Layout n N H a M κ D p₀ b₀)
include z₀

theorem pos : 0 < N := by have := z₀.space;have := NeZero.pos n;omega
theorem highPos : 0 < H := lt_of_lt_of_le (by decide) z₀.large

theorem cols : n ≤ N := by have := z₀.space;omega
theorem room : H*H ≤ N := by have := z₀.space;omega
theorem rank : Compact.Size b₀ n ≤ H*H := by have := z₀.few;omega
theorem runs : D.1 ≤ H*H := by have := z₀.few;omega

theorem both (k : ℕ) (u : upper k) : lower k := by
  rcases u with ⟨l,v⟩
  have e : (N*a) ≤ N*H := Nat.mul_le_mul_left _ z₀.bottom
  exact ⟨e.trans_lt l,v⟩

theorem middle : Stacks n κ (fun k => ¬lower k) (fun k => lower k ∧ ¬upper k)
    (fun k => ¬upper k) := by
  constructor
  · intro k _
    have := z₀.both k
    tauto
  exact fun _ _ x _ _ y u => y (upward _ _ u x.1)

theorem mark : Picked κ.1 D (fun k => lower k ∧ ¬upper k)
    (overOnly κ.1 (tags (low)) (tags (high))) := by
  apply z₀.raw.picked
  · refine ⟨fun _ e _ _ _ u v t w i j => ?_⟩
    exact ⟨z₀.raw.advance e u v (t.trans_lt w) i.1,
      fun b => j.2 (z₀.raw.advance e (u.trans v) t w b)⟩
  intro k r
  rw [overOnly,tab_in _ _ r,Bool.and_eq_true,z₀.raw.tags_eq r,← z₀.raw.tags_eq
    (y₀:=sort N H H) (b₀:=b₀) r]
  simp

theorem model : Model n N H M b₀ κ D p₀ (fun k => lower k ∧ ¬upper k)
    (overOnly κ.1 (tags (low)) (tags (high))) :=
  ⟨z₀.raw,z₀.mark,z₀.rank,z₀.runs,z₀.cols,z₀.runs.trans z₀.room,
    z₀.slots,z₀.active,z₀.narrow,z₀.depth.mono (fun _ _ q => q.1)⟩

theorem motion (b : Match.Lined (χ₀) (lowTable κ b₀ N H a K) V₀) :
    Match.Lined (χ₀) (lowTable κ b₀ N H H K) (raiseUp n N H a M κ D p₀ b₀ V₀) := by
  unfold lowTable
  rw [z₀.middle.transport z₀.raw le_rfl]
  exact z₀.model.moved (e:=false) b

theorem address (K : Matrix (Fin n) (Fin n) F) (t : Alt K)
    (b : Match.Lined (χ₀) (lowTable κ b₀ N H a K) V₀) (r : Match.Lined (χ₀) K R) :
    ContactsAt κ (χ₀) K (reveal n N H a M κ D p₀ b₀ R V₀) :=
  observed z₀.raw over_divides z₀.raw.picked_low z₀.raw.picked_high
    (fun _ => rfl) t r (z₀.motion b)

theorem capacity :
    Panel.Limits H (intervals κ.1 D (tags (high))).1 (2*H*M) := by
  have u := (z₀.raw.picked_high (y₀:=sort N H H) (b₀:=b₀)).partition
  have v : (intervals κ.1 D (tags (high))).1 ≤ 2*H*(M*M) := by
    rcases z₀.depth.mono (fun k _ => z₀.both k) with v|v
    · exact (u.count z₀.raw).trans (tall_count z₀.pos z₀.highPos z₀.cols z₀.rank (fun _ _ x => x) v)
    exact u.le.trans ((Nat.le_succ _).trans (v.2.trans
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) z₀.highPos))))
  refine ⟨z₀.large,u.le.trans z₀.runs,?_,?_⟩
  · exact le_trans (show H ≤ 2*H by omega) (Nat.le_mul_of_pos_right _ z₀.active)
  exact le_trans (Nat.mul_le_mul_left H v)
    (by nlinarith [Nat.zero_le (H*H*M*M)])

theorem estimate (δ : ℝ) (V : Grid F) : Estimate δ n N H (2*H*M) κ D p₀ b₀
    (Raw.complement κ.1 (tags (high))) (tags (high)) V := by
  have x := z₀.raw.picked_high (y₀:=sort N H H) (b₀:=b₀)
  have y := x.partition.straight z₀.raw
  have b : Compact.count (Compact.build b₀ n) = Compact.Size b₀ n := (Compact.built _ _).size
  have w : Compact.count (Compact.build b₀ n)+(intervals κ.1 D (tags (high))).1+1 ≤ H*H := by
    rw [b]
    exact le_trans (by gcongr; exact x.partition.le) z₀.few
  exact ⟨⟨inferInstance,_,z₀.raw,z₀.raw.picked_low,z₀.cols,z₀.slots,
      scaled_small z₀.pos z₀.highPos⟩,z₀.rank,z₀.runs,pictured y (fun _ => rfl) z₀.capacity w,
    (Nat.mul_le_mul_left 2 (Nat.add_le_add_left w n)).trans z₀.space,z₀.room⟩

end Layout

end NR15.Root.Slice
