import NR15.Fathom.Numbers
import NR15.Fathom.Sides
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Fathom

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
local notation "Y₀" => file n d κ
local notation "V₀" => Observed.ranges n κ D p₀
local notation "Z₀" => Fast.cache Y₀ V₀
local notation "P₀" => Old.area n κ


def keep (p : Mouth.Scale) (κ : Replace.Packet F) (μ : Fin n → Prop) (cap : Fin n → ℕ)
    (all high : Bool) (o : ℕ) :=
  outside κ μ cap o ∧ (all = true ∨ (high = true ↔ p.2.2 < Mouth.mass p (Old.area n κ o)))

def test (C : Fast.Cache F) (g first line : Mem ℕ) (all high : Bool) (o : ℕ) :=
  let j := Fast.zone C.1.1.2.1 o
  let i := Fast.peak C.1.1.1 o
  decide (g i < Fast.height C i o + 3) && decide (o < first j) &&
    (all || (high == decide (line j ≤ o)))

def flags (C : Fast.Cache F) (g first line : Mem ℕ) (all high : Bool) :=
  tab false C.1.1.1.count (test C g first line all high)

def prepared (n d : ℕ) (p : Mouth.Scale) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (m : Mem Bool) (g : Mem ℕ) (all high : Bool) :=
  let vs := Observed.ranges n κ D p₀
  flags (Fast.cache (file n d κ) vs) g (Ruler.entries n vs m) (borders n p κ D) all high

theorem voting (h : Hull.Given n d N H Q κ D p₀ μ m)
    (v : Uniform κ (fun i : Fin n => g i.val)) (b : o < κ.1) :
    g (Fast.peak (Y₀) o) < Fast.height (Z₀) (Fast.peak (Y₀) o) o + 3 ↔
      o ∉ region κ (fun i : Fin n => g i.val) 3 := by
  have i := (h.proper b).pivot
  rw [(listed h).pivot o b,depth h b]
  exact ⟨fun e r => e.not_ge (r.2 _ i),fun r => lt_of_not_ge (fun e => r (v b _ i e))⟩

theorem prepared_eq (h : Hull.Given n d N H Q κ D p₀ μ m)
    (v : Uniform κ (fun i : Fin n => g i.val)) (b : o < κ.1) (p : Mouth.Scale)
    (all high : Bool) :
    prepared n d p κ D p₀ m g all high o = true ↔ keep p κ μ (fun i => g i.val) all high o := by
  obtain ⟨r,l,u⟩ := (correct_spans h).zone_valid (o:=o) b
  have e := (flagged_at h r l u).not
  rw [not_le] at e
  change o < Ruler.entries n (V₀) m (Fast.zone D o) ↔ ¬ Reel.flagged κ μ o at e
  have e₀ : borders n p κ D (Fast.zone D o) ≤ o ↔ _ := border_eq h p r l u
  rw [prepared,flags,tab_in _ _ (show o < (Z₀).1.1.1.count from b)]
  change test (Z₀) g (Ruler.entries n (V₀) m) (borders n p κ D) all high o = true ↔ _
  rw [test]
  change (decide (g (Fast.peak (Y₀) o) < Fast.height (Z₀) (Fast.peak (Y₀) o) o + 3) &&
      decide (o < Ruler.entries n (V₀) m (Fast.zone D o)) &&
      (all || (high == decide (borders n p κ D (Fast.zone D o) ≤ o)))) = true ↔ _
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,keep,NR15.Root.High.Logbook.outside,
    voting h v b,e]
  rw [beq_iff_eq,show (high = decide (borders n p κ D (Fast.zone D o) ≤ o)) ↔ _ from Bool.eq_iff_iff,decide_eq_true_eq,e₀]


end NR15.Fathom
