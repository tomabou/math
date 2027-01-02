import NR15.Root.MdSweep
import NR15.Root.MdTrimPay
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Tidy
open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Fold
open NR53.Phys.Reader.Collect NR53.Phys.Reader.Collect.Balance NR53.Front.Pile
open NR15.Root.Slice NR53.Branched.Reduce
local notation "pt" => NR53.Postorder.Split.cut
variable {o : ℕ}

open NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested NR15.Root.Mid
variable {γ : Upper (Fin n)} {ρ : Fin n → Fin n} {χ : Fin n → Bool}

open NR53.Branched.Rescan.Period NR53.Branched.UpperFile
open NR53.Postorder.Split.Pages.LocalPath NR53.Wedge.Recover
open NR53.Wedge.Spin.Deferred.Nested.Cut

open NR53.Wedge.Spin.Deferred.Nested.Cut.Lens
open NR15.Root.Needles
variable {z : Lens F}
local notation "idx" => NR53.Wedge.Spin.Deferred.Nested.Cut.Lens.rank

open NR15.Tier.Track
variable {c₀ : ℕ → Option ℤ} {w : Set (Fin n) → Prop}
local notation "old₀" => orderTag n κ
local notation "new₀" => orderTag n (clip n κ m)

variable {b₀ m₀ : Mem Bool} {M : ℕ} {V₀ : Grid F}
local notation "χ₀" => fun i : Fin n => b₀ i.val
local notation "high" => heavy n κ b₀ (sort N H a)
local notation "low" => fun k => ¬high k
local notation "book" => shelf n κ D p₀ m
local notation "view" => clip n κ m
local notation "guide" => Data.thin (book)
omit [NeZero n]

def bill (δ : ℝ) (N H M Q : ℕ) := 2*Slice.tally δ N H (2*H*M) + Hull.price δ N H Q
variable {a₀ : ι → Replace.Packet F} {f : ι → Postorder.Split.Table} {p : ι → Mem ℕ}
  {n₀ N₀ H₀ k₀ M₀ Q₀ : ι → ℕ} {l₀ g : ι → Mem Bool}
  {ν : ∀ i, Fin (n₀ i) → Prop}

theorem charged_budget (δ₀ : 0 < δ) (u : Order n N H a M Q κ D p₀ b₀ μ m₀) :
    Hull.price δ N H Q ≤ bill δ N H M Q ∧ 2*Slice.tally δ N H (2*H*M) ≤ bill δ N H M Q := by
  have h := u.valid.permit
  have q := (h.budget δ₀.le).trans (h.whole δ₀.le)
  have r := (u.exact.estimate δ 0).high.one
  unfold bill
  constructor <;> linarith only [q,r]

theorem paid_mask (v : ∀ i, Exact (n₀ i) (N₀ i) (H₀ i) (H₀ i) (M₀ i) (a₀ i) (f i) (p i) (l₀ i))
    (V : ι → Grid F) (e : ∀ i, base (N₀ i) ≤ S i)
    (c : ∀ i, ((f i).1:ℝ)*rate (N₀ i) ≤ S i) :
    Paid F (fun i => onlyTicket (n₀ i) (N₀ i) (H₀ i) (k₀ i) (M₀ i) (a₀ i) (f i) (p i) (l₀ i)
      (V i)) (fun i => mask (n₀ i) (N₀ i) (H₀ i) (k₀ i) (a₀ i) (f i) (l₀ i)) S := by
  let A := fun i => onlyTicket (n₀ i) (N₀ i) (H₀ i) (k₀ i) (M₀ i) (a₀ i) (f i) (p i) (l₀ i) (V i)
  have x := Paid.input (F:=F) (a:=A) (T:=S)
  have b : Budget S := fun i => (one_base _).trans (e i)
  have d (i) := (v i).estimate 0 0
  have f₀ : Fixed F (fun x : Only F × ℕ => loadOnly x.1 x.2) := by circuit
  have z := ((x.pair x.fst.fst.snd.snd.snd.fst).thenFixed f₀ b).seq (paid_tags _ N₀
    (fun i => (d i).cols) (fun i => (d i).length) (fun i _ => (v i).boundary) e c)
  have r : Fixed F (fun x : (ℕ × Mem Bool) × ℕ => !(x.1.2 x.2)) := by circuit
  exact (x.fst.snd.snd.fst.fst.pair z).seq (Fixed.left.payTab (.bit false) r _ b
    (fun i => (base_nat (d i).length).trans (e i)))

theorem paid_sweep (δ₀ : 0 < δ)
    (v : ∀ i, Order (n₀ i) (N₀ i) (H₀ i) (k₀ i) (M₀ i) (Q₀ i) (a₀ i)
      (f i) (p i) (l₀ i) (ν i) (g i))
    (V : ι → Grid F) (e : ι → Bool) :
    Paid F (fun i => (onlyTicket (n₀ i) (N₀ i) (H₀ i) (k₀ i) (M₀ i) (a₀ i) (f i) (p i) (l₀ i)
      (V i),g i,e i)) (fun i => sweep (n₀ i) (N₀ i) (H₀ i) (k₀ i) (a₀ i)
        (f i) (p i) (l₀ i) (g i) (e i) (V i)) (fun i => bill δ (N₀ i) (H₀ i) (M₀ i) (Q₀ i)) := by
  let A := fun i => (onlyTicket (n₀ i) (N₀ i) (H₀ i) (k₀ i) (M₀ i) (a₀ i) (f i) (p i) (l₀ i)
    (V i),g i,e i)
  let T := fun i => bill δ (N₀ i) (H₀ i) (M₀ i) (Q₀ i)
  have q := fun i => charged_budget δ₀ (v i)
  have d := fun i => (v i).exact.estimate δ 0
  let U := fun i => Slice.tally δ (N₀ i) (H₀ i) (2*H₀ i*M₀ i)
  have y : Budget U := fun i => (d i).high.one
  have t : ∀ i, 2*U i ≤ T i := fun i => (q i).2
  have h (i) : U i ≤ T i := by linarith [t i,y i]
  have c := fun i => (v i).exact.funds (δ:=δ)
  have d₀ : Budget T := fun i => (y i).trans (h i)
  have b := fun i => (d i).high.base_time.trans (h i)
  have u (i) : ((a₀ i).1:ℝ) ≤ T i := (base_nat (d i).length).trans (b i)
  have t₀ (i) : ((f i).1:ℝ)*rate (N₀ i) ≤ U i := c i
  have t₁ (i) : ((f i).1:ℝ)+1 ≤ T i := by
    have r := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) (f i).1) (line_one (N₀ i))
    have m : ((f i).1:ℝ) ≤ U i := r.trans (t₀ i)
    linarith [t i,y i]
  have t₂ (i) : ((f i).1:ℝ)*((n₀ i:ℝ)+1) ≤ T i := by
    apply le_trans _ ((t₀ i).trans (h i))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_trans _ (le_mul_of_one_le_right (zero_le_one.trans (one_base _))
      (Nat.one_le_cast.mpr (logFactor_pos _)))
    exact add_le_add_left (Nat.cast_le.mpr (d i).cols) _
  have x := Paid.input (F:=F) (a:=A) (T:=T)
  have j := x.fst.seq (paid_mask (k₀:=k₀) (fun i => (v i).exact) V b (fun i => (t₀ i).trans (h i)))
  have z := x.fst.fst.fst
  have t := x.fst.fst.snd
  have w := t.snd
  have a₁ := ((z.fst.pair w.fst).pair j).seq (pay_clip _ d₀ u)
  have a₂ := (((z.fst.pair w.fst.fst).pair w.snd).pair j).seq (pay_out _ d₀ u t₁ t₂)
  exact (((z.fst.pair z.snd.snd.fst).pair t.fst).pair (((a₁.pair a₂).pair x.snd.fst).pair
    (x.snd.snd.pair x.fst.snd))).seq ((Match.paid_guided δ₀ (fun i => (v i).valid) e V).mono
      (fun i => (q i).1))

end NR15.Root.Tidy
