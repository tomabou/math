import NR15.Root.MdOrigin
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


abbrev Only (F : Type) := ((ℕ × ℕ × ℕ × ℕ × ℕ) × Mem Bool × Splice.Strip F) × Grid F

def onlyTicket (n N H a M : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (b : Mem Bool) (V : Grid F) : Only F :=
  (((n,N,H,a,M),b,κ,D,p₀),V)

def insideTable (x : Only F) :=
  viewAll x.1.1.1 x.1.1.2.1 x.1.1.2.2.1 x.1.1.2.2.2.1 x.1.1.2.2.2.2
    x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.1.2.1 x.2

def loadOnly (x : Only F) (a : ℕ) :=
  scaleAt x.1.1.1 x.1.2.2.1 x.1.2.1 x.1.2.2.2.1 (sort x.1.1.2.1 x.1.1.2.2.1 a)

omit [NeZero n]
variable {a₀ : ι → Replace.Packet F} {f : ι → Postorder.Split.Table} {p : ι → Mem ℕ}
  {n₀ N₀ H₀ k₀ M₀ : ι → ℕ} {l₀ : ι → Mem Bool}

theorem paid_viewAll (δ₀ : 0 < δ)
    (v : ∀ i, Exact (n₀ i) (N₀ i) (H₀ i) (k₀ i) (M₀ i) (a₀ i) (f i) (p i) (l₀ i))
    (V : ι → Grid F) :
    Paid F (fun i => onlyTicket (n₀ i) (N₀ i) (H₀ i) (k₀ i) (M₀ i) (a₀ i) (f i) (p i) (l₀ i)
      (V i)) (fun i => viewAll (n₀ i) (N₀ i) (H₀ i) (k₀ i) (M₀ i) (a₀ i)
        (f i) (p i) (l₀ i) (V i)) (fun i => price δ (N₀ i) (H₀ i) (M₀ i)) := by
  let A := fun i => onlyTicket (n₀ i) (N₀ i) (H₀ i) (k₀ i) (M₀ i) (a₀ i) (f i) (p i) (l₀ i) (V i)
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
  have f₀ : Fixed F (fun x : Only F × ℕ => loadOnly x.1 x.2) := by circuit
  have L (m : ι → ℕ) (h : Paid F A m T) :
      Paid F A (fun i => tags (loadOnly (A i) (m i))) T :=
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
    (u.fst.pair ((u.snd.pair h).pair (((Fixed.bit (F:=F) false).paid A b).pair x.snd)))
  have P := y.seq ((paid_material δ₀ (fun i => (v i).valid) (fun _ => false) V).mono d)

  have G := ((z.fst.pair (u.snd.pair q)).pair (u.fst.pair P)).seq (paid_recover
    (fun i => (e i).ok) (fun i => raiseUp (n₀ i) (N₀ i) (H₀ i) (k₀ i) (M₀ i) (a₀ i)
      (f i) (p i) (l₀ i) (V i)) b
    (fun i => ((e i).high.pay (e i).count le_rfl).trans (s i)))
  exact G.pair ((x.fst.pair (G.pair x.snd)).seq (paid_reveal δ₀ v
    (fun i => smallData (n₀ i) (N₀ i) (H₀ i) (k₀ i) (M₀ i) (a₀ i)
      (f i) (p i) (l₀ i) (V i)) V))

end NR15.Root.Slice
