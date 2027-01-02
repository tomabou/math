import NR15.Wind.Origin
import NR15.Current.Registry
import NR15.Root.HiPassage
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High.Logbook

open NR53 NR15 Finset
open scoped Classical
open NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar
variable {F : Type} [Field F] [DecidableEq F] {n k l a b t s : ℕ}
  {i j : Fin n} {f g : Replace.Packet F}
  {p q : Pile F} {x y : Cabinet F}
local notation "P" => Old.area n f

open NR53.Phys.Bands
local notation "U" => Prod.fst f

local notation "Q" => Old.area n g
local notation "V" => Prod.fst g
open NR53.Repair.Actual.Middle NR53.Branched.Rescan.Renew NR53.Wedge
variable {d r m : ℕ} {out : Raise.Done F} {labels : Mem ℕ} {v : Grid F}
  {α : Spin.Structure (Fin n)} {π σ χ : Fin n → ℤ} {B : FamilyOut F (Fin n)}
  {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {θ : Bool}


theorem Passage.full_code (e : Passage n f g {k | k < f.1}) (i : Fin n) (b : k ≤ f.1) :
    code f i.val k = code g i.val k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    specialize ih (Nat.le_of_succ_le b)
    have v := Set.ext_iff.mp (e.group k b) i
    by_cases h : i ∈ P k
    · rw [at_head h,at_head (v.mp h),ih,e.identical k b i h]
    rw [Cedar.skipped h,Cedar.skipped (mt v.mpr h),ih]

theorem Passage.full_film (e : Passage n f g {k | k < f.1}) (i : Fin n) :
    film f i.val = film g i.val := by
  rw [film,film,← e.len]
  exact e.full_code i le_rfl

variable [NeZero n]

theorem shape_of_reel (v : Reel.Orderly n f) (u : Cedar.Legal n f) : Pine.Shape n f := by
  refine ⟨?_,u.named⟩
  intro k l e h i r s
  rcases e.eq_or_lt with rfl|w
  · exact Set.Subset.rfl
  exact (v.monotone k l w h).resolve_right (fun d => Set.disjoint_left.mp d s r)

theorem book (w : Pine.Shape n out.2.1) (e : Cedar.Legal n out.2.1) (h : d ≤ n) :
    Registry n (Middle.deck (folio n d labels out) r v) out.2.1 := by
  have q : Passage n out.2.1 (folio n d labels out).tape {k | k < out.2.1.1} :=
    Passage.crop (all_axes (x:=out.1) (κ:=out.2.1) h).slots e (fun _ y => y)
  exact ⟨w,fun i => (q.full_film i).trans
    (Cedar.played (x:=folio n d labels out) rfl i).symm⟩

end NR15.Root.High.Logbook
