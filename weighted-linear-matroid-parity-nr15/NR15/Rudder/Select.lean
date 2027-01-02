import NR15.Fathom.Mask
import NR15.Tier.HfPair
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Rudder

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

open NR53.Repair.Actual.Observed NR53.Phys.Reader
variable {vs : Fast.Ranges} {o : ℕ} {p : Mouth.Scale} {cap : Fin n → ℕ}
  {g : Mem ℕ} {sel : Mem Bool} {f : ℕ → Prop}

open NR15.Root.High.Logbook

open NR15.Filtered NR15.Radius NR15.Ruler NR15.Fathom
variable {file₀ : Refill.File F} {r₁ : ℕ} {sel₀ : Mem Bool}
local notation "Q₀" => Old.route (id : Fin n → Fin n) file₀ (Middle.silent F n)


def select (x : Refill.File F) (sel : Mem Bool) (r : ℕ) :=
  tab false x.count (fun k => sel k && decide (Fast.peak x k < r))

def sub (n : ℕ) [NeZero n] (x : Refill.File F) (f : ℕ → Prop) (r k : ℕ) :=
  f k ∧ (Old.pin n x.tape k).val < r

def sublog (x : Refill.File F) (vs : Fast.Ranges) (sel : Mem Bool) (r : ℕ) :=
  Ruler.compact x vs (select x sel r) r

def pair (n d : ℕ) (x : Refill.File F) (vs : Fast.Ranges) (sel : Mem Bool) : Log.Pair F :=
  (sublog x vs sel n,sublog x vs sel d)

variable (h : Sparse.Listed n a file₀ vs) (w : r = n ∨ r = a)
include h

theorem chosen (s : ∀ k < file₀.count, sel k = true ↔ f k) (k : ℕ) (q : k < file₀.count) :
    select file₀ sel r k = true ↔ sub n file₀ f r k := by
  rw [select,tab_in _ _ q,Bool.and_eq_true,decide_eq_true_iff,s k q,h.pivot _ q]
  rfl

include w

theorem side (p : k < vs.1.1)
    (e : Ruler.sliceCol n file₀ vs (select file₀ sel r) k i ≠ 0) : i.val < r := by
  rcases w with rfl|rfl
  · exact i.isLt
  obtain ⟨_,y,b,d,_⟩ := Ruler.event h p e
  rw [select,tab_in _ _ (y.trans_le (h.good.partition.upper p))] at b
  have s := (Bool.and_eq_true _ _).mp b
  have t := h.support _ (y.trans_le (h.good.partition.upper p)) _ d
  have g := h.pivot _ (y.trans_le (h.good.partition.upper p))
  rw [g] at s
  exact of_decide_eq_true (t.trans s.2)

theorem compacted (s : ∀ k < file₀.count, sel k = true ↔ f k) (d₁ : r ≤ n) :
    Log.Valid n (sublog file₀ vs sel r) ∧ Log.product n (sublog file₀ vs sel r) =
      Filtered.chain (shearAt (Q₀)) (sub n file₀ f r) file₀.count :=
  Ruler.written h d₁ (fun _ t _ => side h w t) (chosen h s)


end NR15.Rudder
