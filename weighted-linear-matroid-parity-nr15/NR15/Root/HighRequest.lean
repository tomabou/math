import NR15.Root.HighFill
import NR15.Root.HighAmounts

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

local notation "a₁" => fun i => ((d₀) i, answers (T i) (X i))
local notation "a₂" => fun i => (((a₁) i,V i),P i)
local notation "a₃" => fun i => ((a₂) i,L i)
local notation "m₀" => fun i => task (T i) (X i) (L i) (P i)

theorem paid_choose : Paid F a₃ (fun i => choose (T i) (X i) (L i) (P i)) U := by
  have w := Paid.input (F:=F) (a:=a₃) (T:=U)
  have z := w.fst.fst.fst
  have j := z.fst.seq (paid_atlas T X)
  have b := z.seq (paid_bids T X)
  have v := z.fst.seq (paid_vote T X)
  have s := (z.fst.pair (w.snd.pair w.fst.snd)).seq (paid_sizes T X P L)
  let Y := ℕ × Bool × Mem ℕ × ℕ × Mem ℕ
  let f := fun y : Y × ℕ =>
    if y.1.2.1 || decide (y.1.2.2.1 y.2 ≤ y.1.2.2.2.1) then y.1.2.2.2.2 y.2 else 0
  have g : Fixed F f := by unfold f; circuit
  exact (j.fst.pair (v.fst.pair (s.pair (w.fst.snd.snd.snd.pair b)))).seq
    (Fixed.left.payTab (.num 0) g _ (budget T X)
      (fun i => (square T X).line i (width_lt T X i).le))

theorem paid_task : Paid F a₃ (fun i => Motion.input ((m₀) i)) U := by
  have w := Paid.input (F:=F) (a:=a₃) (T:=U)
  have z := w.fst.fst.fst.fst
  have v := (z.seq ((Consent.paid_job T X).mono (fun _ => work_le))).fst
  have r := v.fst.fst
  have t := v.snd.snd.fst
  have u := z.seq (paid_duration T X)
  have j := z.seq (paid_atlas T X)
  have b := paid_choose (δ:=δ) T X V P L
  have s := (r.pair (t.pair (j.pair b))).seq
    (paid_shift (square T X) (fun i => (rows_lt T X i).le)
      (width_lt T X) (fun i => (Nat.le_succ _).trans (tree_lt T X i).le))
  let Y := ℕ × ℕ × Mem ℕ × Mem ℕ
  have y := Fixed.var (F:=F) (X:=Y × ℕ)
  have f := y.fst.snd.fst.dec (y.fst.snd.snd.fst.get (y.fst.snd.snd.snd.get y.snd))
  have g := (r.pair (u.pair (b.pair j.snd.fst))).seq
    (Fixed.left.payTab (.num 0) f _ (budget T X) (fun i => (square T X).line i (rows_lt T X i).le))
  exact (r.pair (u.pair (g.pair s.snd))).pair z.snd

theorem paid_motion (a : ∀ i, Consent.Active (T i) (X i))
    (h : ∀ i, Window.Stored (warehouse (X i)) (V i).1) :
    ∃ S : I → Search.Labels, (∀ i, Search.Optimal (Lines.graph F)
      (Lines.prepare (core (T i) (X i) (V i).1)) (S i)) ∧
      Paid F a₂ (fun i => Motion.input (task (T i) (X i) (S i) (P i))) U := by
  have w := Paid.input (F:=F) (a:=a₂) (T:=U)
  have c := paid_core T X V w.fst.fst.fst w.fst.snd
    (w.fst.fst.seq (paid_strength T X))
  obtain ⟨s,b,g⟩ := Lines.supply (x:=fun i => core (T i) (X i) (V i).1)
    (T:=U) (fun i => search_time) (fun i => proper (a i) (h i))
  exact ⟨s,b,(w.pair (c.seq g)).seq (paid_task T X V P s)⟩

end Glide
end NR15.Root.High
