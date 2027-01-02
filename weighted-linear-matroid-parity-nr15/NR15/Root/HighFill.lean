import NR15.Root.HighVote
import NR15.Root.HighData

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

local notation "j₀" => fun i => ((d₀) i,L i,P i)

theorem rooms (i : I) : (width (T i) (X i):ℝ) * (Digit.width (X i)+1 : ℝ) ≤ (U) i := by
  apply le_trans _ area
  have b : width (T i) (X i) ≤ 2*((T i).rows+1) := by
    refine (Nat.succ_le_succ (count_le _)).trans ?_
    change (T i).a.2.2.2.1 + 1 ≤ _
    have := (T i).bounds
    omega
  have w := Nat.cast_le (α:=ℝ) |>.mpr b
  push_cast at w ⊢
  apply le_trans (mul_le_mul_of_nonneg_right w (by positivity))
  have y : 2 ≤ (32 * logFactor (2*Digit.width (X i)):ℝ) := by
    linarith [Nat.one_le_cast (α:=ℝ) |>.mpr (logFactor_pos (2*Digit.width (X i)))]
  rw [mul_assoc,mul_comm]
  have e : (Digit.width (X i)+1:ℝ)*((T i).rows+1:ℝ) ≤ Consent.cost (T i) (X i) := (le_add_of_nonneg_left (by positivity)).trans (work (t:=T i) (x:=X i))
  rw [mul_comm (Digit.width (X i)+1:ℝ)] at e
  exact mul_le_mul e y (by positivity) (((readyWork id).budget.nonneg (Consent.job (T i) (X i))))

theorem paid_sizes :
    Paid F j₀ (fun i => sizes (T i) (X i) (L i) (P i)) U := by
  let Y := ℕ × ℕ × Search.Labels × Mem ℕ × Mouth.Scale
  let g := fun y : (Y × ℕ) × ℕ =>
    let x := y.1.1
    let s := x.2.2.1 y.2
    let c := x.2.2.2.1 s.2
    if 0 < s.1 then
      if (if c < x.1 then c else 0) = y.1.2 then Mouth.value x.2.2.2.2 y.2 else 0
    else 0
  have z : Fixed F g := by unfold g; dsimp only [Mouth.value]; circuit
  have w := Paid.input (F:=F) (a:=j₀) (T:=U)
  have j := w.fst.seq (paid_atlas T X)
  have c := paid_offers T X w.fst j.snd.fst
  have n := w.fst.snd.fst.snd.snd.fst.fst.fst.fst.fst.fst
  exact (j.fst.pair (n.pair (w.snd.fst.pair (c.pair w.snd.snd)))).seq
    (Fixed.left.tableSum Fixed.right.fst z _ (budget T X) (rooms T X))

end Glide
end NR15.Root.High
