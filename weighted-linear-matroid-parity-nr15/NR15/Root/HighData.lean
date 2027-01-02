import NR15.Root.HighInvoice
import NR15.Run.Compile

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

variable {J : Type} {a : I → J} {f : I → Mem ℕ}

theorem paid_offers (z : Paid F a d₀ U) (q : Paid F a f U) :
    Paid F a (fun i => Glow.offers (warehouse (X i)) (T i).rows (X i).1.1.2 (f i)) U := by
  have b := (square (δ:=δ) T X).budget
  have c := z.snd.fst.snd.snd.fst
  have t := (z.seq ((Consent.paid_job T X).mono (fun _ => work_le))).fst.fst.fst
  let Y := ℕ × ℕ × Mem Bool × Mem ℕ × Mem ℕ
  let g := fun y : (Y × ℕ) × ℕ =>
    if y.1.1.2.2.1 y.2 && decide (y.1.1.2.2.2.1 y.2 = y.1.2)
      then y.1.1.2.2.2.2 y.2 else 0
  have v : Fixed F g := by unfold g; circuit
  exact (c.fst.fst.fst.fst.fst.pair (t.pair (z.snd.fst.fst.snd.pair (c.fst.snd.pair q)))).seq
    (Fixed.left.tableSum Fixed.right.fst v _ b (fun i =>
      (tab_bounds (t:=T i) (x:=X i)).2.2.2.1))

set_option maxHeartbeats 600000 in
theorem paid_panel (z : Paid F a d₀ U) (v : Paid F a V U) :
    Paid F a (fun i => Glow.panel (warehouse (X i)) (V i).1) U := by
  let g := fun y : ((Mem ℕ × Grid F) × ℕ) × ℕ =>
    if y.1.1.1 y.1.2 = y.1.1.1 y.2 then 0 else y.1.1.2 (y.1.2+1) (y.2+1)
  have c := z.snd.fst.snd.snd.fst.fst.fst.fst
  let Y := (ℕ × ℕ) × Mem ℕ × Grid F
  have w : Fixed F (fun y : (Y × ℕ) × ℕ => g ((y.1.1.2,y.1.2),y.2)) := by
    unfold g; circuit
  exact (c.fst.pair (c.snd.fst.pair v.fst)).seq
    (Fixed.left.snd.grid Fixed.left.fst (.lit (0:F)) w _ (square T X).budget
      (fun i => by
        have e := tab_bounds (t:=T i) (x:=X i) (δ:=δ)
        exact ⟨e.2.1,e.1,e.2.2.1⟩))

theorem paid_core (z : Paid F a d₀ U) (v : Paid F a V U)
    (p : Paid F a (fun i => strength (T i) (X i)) U) :
    Paid F a (fun i => core (T i) (X i) (V i).1) U := by
  have q := paid_offers T X z p
  have m := paid_panel T X V z v
  have c := z.snd.fst.snd.snd.fst.fst.fst
  have y := c.fst.fst.pair (c.fst.snd.fst.pair (m.pair c.fst.snd.snd.snd))
  exact y.pair (c.snd.pair q)

end Glide
end NR15.Root.High
