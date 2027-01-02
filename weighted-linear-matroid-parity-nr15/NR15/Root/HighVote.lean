import NR15.Root.HighInvoice
import NR53.RatioNatural

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Glide
open NR15.Flag NR53.Forest NR53.Phys NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
   (T : I → Digit.Stage F) (X : I → Digit.Frame F) (V : I → RankedGrid F)
   (P : I → Mouth.Scale) (L : I → Search.Labels)
local notation "U" => fun i => fee δ (T i) (X i)
local notation "n₀" => fun i => spanTree (Prod.fst (Consent.job (T i) (X i)))
local notation "d₀" => fun i => Digit.Stage.record (T i) (X i)

theorem budget : Budget U := fun _ => one

theorem rows_lt (i : I) : (T i).rows < (n₀) i := by
  change (T i).rows < (T i).rows + (T i).a.2.2.2.1 + 2
  omega

theorem tree_lt (i : I) : (Consent.tree (T i) (X i)).1+1 < (n₀) i := by
  change (T i).a.2.2.2.1+1 < (T i).rows + (T i).a.2.2.2.1 + 2
  omega

theorem width_lt (i : I) : width (T i) (X i) < (n₀) i :=
  (Nat.succ_le_succ (count_le _)).trans_lt (tree_lt T X i)

theorem paid_atlas : Paid F d₀ (fun i => atlas (T i) (X i)) U := by
  have z := (Consent.paid_job T X).mono (fun _ => work_le (δ:=δ))
  exact (z.fst.fst.fst.pair z.fst.snd.snd.fst).seq
    (paid_graph (square T X) (rows_lt T X) (tree_lt T X))

theorem paid_vote : Paid F d₀ (fun i => vote (T i) (X i)) U := by
  have z := (Consent.paid_job T X).mono (fun _ => work_le (δ:=δ))
  exact Rule.paid (square T X) (rows_lt T X) (tree_lt T X) z.fst.fst.fst
    z.fst.snd.snd.fst z.fst.snd.snd.snd ((Fixed.num 0).empty.paid _ (budget T X))
    ((Fixed.num 0).paid _ (budget T X))

theorem paid_window : Paid F d₀ (fun i => window (T i) (X i)) U := by
  have b := budget (δ:=δ) T X
  have a := (Consent.paid_job T X).mono (fun _ => work_le (δ:=δ))
  have q := a.fst.fst.fst.seq (Ordinary.Route.SquareRoot.paid_sqrt F _ b
    (fun i => (tab_bounds ..).2.2.2.2))
  exact ((paid_vote T X).fst.pair q).thenFixed
    (Fixed.left.branch (.num 1) (Fixed.right.inc (.num 1))) b

theorem paid_duration : Paid F d₀ (fun i => duration (T i) (X i)) U := by
  have p := (Consent.paid_limit T X).mono (fun _ => work_le (δ:=δ))
  exact ((paid_vote T X).fst.pair p).thenFixed
    (Fixed.left.branch (.num 1) Fixed.right) (budget T X)

end Glide
end NR15.Root.High
