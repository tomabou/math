import NR15.Root.MdReveal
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


def price (δ : ℝ) (N H M : ℕ) := tally δ N H (2*H*M) + Perch.budget δ N H M

def Exact (n N H a M : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (b : Mem Bool) : Prop :=
  ∃ _ : NeZero n, Layout n N H a M κ D p₀ b

omit [NeZero n]
namespace Exact
variable (y₀ : Exact n N H a M κ D p₀ b₀)
include y₀

theorem estimate (δ : ℝ) (V : Grid F) : Estimate δ n N H (2*H*M) κ D p₀ b₀
    (Raw.complement κ.1 (tags (high))) (tags (high)) V := by
  obtain ⟨_,z⟩ := y₀
  exact z.estimate δ V

theorem valid : Bounds n N H M b₀ κ D p₀ (overOnly κ.1 (tags (low)) (tags (high))) := by
  obtain ⟨i,z⟩ := y₀
  exact ⟨i,_,z.model⟩

theorem funds : (D.1:ℝ)*rate N ≤ tally δ N H (2*H*M) := by
  obtain ⟨_,z⟩ := y₀
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr z.runs)
    (zero_le_one.trans (line_one _))).trans (z.estimate δ 0).high.allow

theorem boundary {j : ℕ} (e : j < D.1) : cut D (j+1) ≤ N := by
  obtain ⟨_,z⟩ := y₀
  exact (z.raw.blocks.upper e).trans z.slots

end Exact

abbrev Show (F : Type) := ((ℕ × ℕ × ℕ × ℕ × ℕ) × Mem Bool × Splice.Strip F) × Grid F × Grid F

def ticket (n N H a M : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (b : Mem Bool) (R V : Grid F) : Show F :=
  (((n,N,H,a,M),b,κ,D,p₀),R,V)

def load (x : Show F) (a : ℕ) :=
  scaleAt x.1.1.1 x.1.2.2.1 x.1.2.1 x.1.2.2.2.1 (sort x.1.1.2.1 x.1.1.2.2.1 a)

def screen (x : Show F) :=
  reveal x.1.1.1 x.1.1.2.1 x.1.1.2.2.1 x.1.1.2.2.2.1 x.1.1.2.2.2.2
    x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.1.2.1 x.2.1 x.2.2

variable {a₀ : ι → Replace.Packet F} {f : ι → Postorder.Split.Table} {p : ι → Mem ℕ}
  {n₀ N₀ H₀ k₀ M₀ : ι → ℕ} {l₀ : ι → Mem Bool}

theorem paid_reveal (δ₀ : 0 < δ)
    (v : ∀ i, Exact (n₀ i) (N₀ i) (H₀ i) (k₀ i) (M₀ i) (a₀ i) (f i) (p i) (l₀ i))
    (R V : ι → Grid F) :
    Paid F (fun i => ticket (n₀ i) (N₀ i) (H₀ i) (k₀ i) (M₀ i) (a₀ i) (f i) (p i) (l₀ i)
      (R i) (V i)) (fun i => reveal (n₀ i) (N₀ i) (H₀ i) (k₀ i) (M₀ i) (a₀ i)
        (f i) (p i) (l₀ i) (R i) (V i)) (fun i => price δ (N₀ i) (H₀ i) (M₀ i)) := by
  let A := fun i => ticket (n₀ i) (N₀ i) (H₀ i) (k₀ i) (M₀ i) (a₀ i) (f i) (p i) (l₀ i) (R i) (V i)
  let T := fun i => price δ (N₀ i) (H₀ i) (M₀ i)
  let C := fun i => tally δ (N₀ i) (H₀ i) (2*H₀ i*M₀ i)
  have e (i) := (v i).estimate δ 0
  have s (i) : C i ≤ T i := le_add_of_nonneg_right
    (zero_le_one.trans ((v i).valid.costly δ₀.le).1)
  have d (i) : Perch.budget δ (N₀ i) (H₀ i) (M₀ i) ≤ T i :=
    le_add_of_nonneg_left (zero_le_one.trans (e i).high.one)
  have b : Budget T := fun i => (e i).high.one.trans (s i)
  have x := Paid.input (F:=F) (a:=A) (T:=T)
  have z := x.fst.fst
  have u := x.fst.snd
  have f₀ : Fixed F (fun x : Show F × ℕ => load x.1 x.2) := by circuit
  have L (m : ι → ℕ) (h : Paid F A m T) :
      Paid F A (fun i => tags (load (A i) (m i))) T :=
    (x.pair h).seq ((f₀.paid _ b).seq (paid_tags _ N₀
      (fun i => (e i).cols) (fun i => (e i).length) (fun i _ => (v i).boundary)
      (fun i => (e i).high.base_time.trans (s i)) (fun i => (v i).funds.trans (s i))))
  have j := L k₀ z.snd.snd.snd.fst
  have g := L H₀ z.snd.snd.fst
  have w (i) := ((base_nat (e i).length).trans (e i).high.base_time).trans (s i)
  have v₁ : Fixed F (fun x : ((ℕ × Mem Bool × Mem Bool) × ℕ) =>
      x.1.2.1 x.2 && !(x.1.2.2 x.2)) := by circuit
  have v₂ : Fixed F (fun x : ((ℕ × Mem Bool) × ℕ) => !(x.1.2 x.2)) := by circuit
  have h := (u.snd.fst.fst.pair (j.pair g)).seq (Fixed.left.payTab (.bit false) v₁ _ b w)
  have q := (u.snd.fst.fst.pair g).seq (Fixed.left.payTab (.bit false) v₂ _ b w)
  have y := (z.fst.pair (z.snd.snd.fst.pair z.snd.snd.snd.snd)).pair
    (u.fst.pair ((u.snd.pair h).pair (((Fixed.bit (F:=F) false).paid A b).pair x.snd.snd)))
  have P := y.seq ((paid_material δ₀ (fun i => (v i).valid) (fun _ => false) V).mono d)
  have F₁ (i) := (v i).estimate δ
    (raiseUp (n₀ i) (N₀ i) (H₀ i) (k₀ i) (M₀ i) (a₀ i) (f i) (p i) (l₀ i) (V i))
  exact (((z.fst.pair (u.snd.pair q)).pair (u.fst.pair x.snd.fst)).pair
    (g.pair (P.pair z.snd.snd.fst))).seq ((paid_observe δ₀ F₁ R).mono s)

end NR15.Root.Slice
