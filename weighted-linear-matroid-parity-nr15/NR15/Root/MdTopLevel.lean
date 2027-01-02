import NR15.Root.MdOriginPaid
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


def transfer (n N H a M : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (b : Mem Bool) (e : Bool) (V : Grid F) :=
  material n H M b κ D p₀ (tags (scaleAt n κ b D (sort N H a))) e V

def fullTable (κ : Replace.Packet F) (K : Matrix (Fin n) (Fin n) F) :=
  through κ (fun _ => True) K κ.1

theorem Raw.charge (h : Raw n χ κ D p₀) (pick : ℕ → Prop) :
    IsUnit (chain (Reel.step n κ) pick κ.1) :=
  Filtered.unit (fun _ b _ => change_unit (h.proper b).diag)

theorem Raw.undo (h : Raw n χ κ D p₀) (pick : ℕ → Prop) (K : Matrix (Fin n) (Fin n) F) :
    Repair.transport (chain (Reel.step n κ) pick κ.1) (through κ pick K κ.1) = K := by
  rw [through,transport_comp,Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (h.charge pick)),transport_one]

namespace Layout
variable (z₀ : Layout n N H a M κ D p₀ b₀)
include z₀

theorem all_large : Model n N H M b₀ κ D p₀ (lower) (tags (low)) :=
  ⟨z₀.raw,z₀.raw.picked_high,z₀.rank,z₀.runs,z₀.cols,z₀.runs.trans z₀.room,
    z₀.slots,z₀.active,z₀.narrow,z₀.depth⟩

theorem transfer_ok {e : Bool}
    (b : Match.Lined (χ₀) (if e then fullTable κ K else lowTable κ b₀ N H a K) V₀) :
    Match.Lined (χ₀) (if e then lowTable κ b₀ N H a K else fullTable κ K)
      (transfer n N H a M κ D p₀ b₀ e V₀) := by
  have eq : fullTable κ K = through κ (lower) (lowTable κ b₀ N H a K) κ.1 :=
    (over_divides (n:=n) (κ:=κ) (b₀:=b₀) (y₀:=sort N H a)).transport z₀.raw le_rfl
  have q := z₀.all_large.moved (e:=e) b
  cases e
  · rw [eq]
    exact q
  change Match.Lined (χ₀)
    (Repair.transport (chain (Reel.step n κ) (lower) κ.1) (fullTable κ K)) _ at q
  rw [eq,z₀.raw.undo] at q
  exact q

end Layout

omit [NeZero n]
theorem Exact.wide (v : Exact n N H a M κ D p₀ b₀) :
    Bounds n N H M b₀ κ D p₀ (tags (low)) := by
  obtain ⟨i,z⟩ := v
  exact ⟨i,_,z.all_large⟩

variable {a₀ : ι → Replace.Packet F} {f : ι → Postorder.Split.Table} {p : ι → Mem ℕ}
  {n₀ N₀ H₀ k₀ M₀ : ι → ℕ} {l₀ : ι → Mem Bool}

theorem paid_transfer (δ₀ : 0 < δ)
    (v : ∀ i, Exact (n₀ i) (N₀ i) (H₀ i) (k₀ i) (M₀ i) (a₀ i) (f i) (p i) (l₀ i))
    (V : ι → Grid F) (e : ι → Bool) :
    Paid F (fun i => (onlyTicket (n₀ i) (N₀ i) (H₀ i) (k₀ i) (M₀ i) (a₀ i) (f i) (p i) (l₀ i)
      (V i),e i)) (fun i => transfer (n₀ i) (N₀ i) (H₀ i) (k₀ i) (M₀ i) (a₀ i)
        (f i) (p i) (l₀ i) (e i) (V i)) (fun i => price δ (N₀ i) (H₀ i) (M₀ i)) := by
  let A := fun i => (onlyTicket (n₀ i) (N₀ i) (H₀ i) (k₀ i) (M₀ i) (a₀ i) (f i) (p i) (l₀ i) (V i),e i)
  let T := fun i => price δ (N₀ i) (H₀ i) (M₀ i)
  let C := fun i => tally δ (N₀ i) (H₀ i) (2*H₀ i*M₀ i)
  have e₁ (i) := (v i).estimate δ 0
  have s (i) : C i ≤ T i := le_add_of_nonneg_right
    (zero_le_one.trans ((v i).valid.costly δ₀.le).1)
  have d (i) : Perch.budget δ (N₀ i) (H₀ i) (M₀ i) ≤ T i :=
    le_add_of_nonneg_left (zero_le_one.trans (e₁ i).high.one)
  have b : Budget T := fun i => (e₁ i).high.one.trans (s i)
  have x := Paid.input (F:=F) (a:=A) (T:=T)
  have z := x.fst.fst.fst
  have u := x.fst.fst.snd
  have f₀ : Fixed F (fun x : Only F × ℕ => loadOnly x.1 x.2) := by circuit
  have L (m : ι → ℕ) (h : Paid F A m T) :
      Paid F A (fun i => tags (loadOnly (A i).1 (m i))) T :=
    (x.fst.pair h).seq ((f₀.paid _ b).seq (paid_tags _ N₀
      (fun i => (e₁ i).cols) (fun i => (e₁ i).length) (fun i _ => (v i).boundary)
      (fun i => (e₁ i).high.base_time.trans (s i)) (fun i => (v i).funds.trans (s i))))
  have j := L k₀ z.snd.snd.snd.fst

  have y := (z.fst.pair (z.snd.snd.fst.pair z.snd.snd.snd.snd)).pair
    (u.fst.pair ((u.snd.pair j).pair (x.snd.pair x.fst.snd)))
  exact y.seq ((paid_material δ₀ (fun i => (v i).wide) e V).mono d)

end NR15.Root.Slice
