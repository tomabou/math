import NR15.Tier.MixItem
/-! Amortized array construction for the block products. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Market
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags NR15.Tier.Deal NR15.Digit
open NR15.Tier.Wire.Reader (Image run cabinet)
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}
open NR15.Flag.Ordered NR15.Root
namespace Passage
variable {I : Type*} (a : I → Passage F)
  {N : I → ℕ} {θ : I → ℝ} {δ : ℝ}

variable (p : 0 < δ) (v : ∀ i, Valid (a i) (N i) (θ i))
include p v

theorem pay_product :
    Paid F a (fun i => product (a i)) (fun i => total (N i) (R (a i)) (θ i) δ) := by
  let T := fun i => total (N i) (R (a i)) (θ i) δ
  let m := fun i => n (a i)
  let w := fun i => work (a i) (θ i) δ
  let g := fun i j => tab (fun _ => 0,fun _ _ => 0) j (item (a i))
  let z := fun j : Tick m => ((a j.1,j.2.val),g j.1 j.2.val)
  let c := fun j : Tick m => w j.1 j.2.val
  have h : Budget T := fun i => budget _ _ (v i).scale p (v i).high
  have t : Budget c := fun j => work_one _ _ _ _
  have base : Paid F a (fun i => g i 0) T := by
    apply ((((Fixed.num 0).empty.pair (Fixed.lit 0).empty.empty).empty).paid a h).congr
    intro i
    funext j
    exact (tab_out _ _ (Nat.zero_le _)).symm
  refine Paid.amortized (s:=g) (U:=w) (n:=m) h
    (fun i j _ => work_one _ _ _ _) 131
    (fun i => by simpa using sum_le _ _ _ (v i) p)
    ((show Fixed F (n (F:=F)) by circuit).paid _ h) base ?_
  have l := Paid.input (F:=F) (a:=z) (T:=c)
  have y := pay_item (fun j : Tick m => a j.1) (fun j => j.2.val) p
    (fun j => v j.1) (fun j => j.2.isLt)
  have e := (l.pair (l.fst.seq y)).thenFixed
    (show Fixed F (fun x : (((Passage F × ℕ) × Mem (Mem ℕ × Grid F)) × (Mem ℕ × Grid F)) =>
      store x.1.2 x.1.1.2 x.2) by circuit) t
  exact e.congr fun j => tab_succ _ _ _

end Passage
end NR15.Tier.Market
