import NR15.Root.HighVote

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

local notation "a₀" => fun i => Consent.source (T i) (X i) (V i)
variable (d : 0 < δ)
    (a : ∀ i, Consent.Board (T i) (X i) (window (T i) (X i)) (duration (T i) (X i)) (V i))
include d a

theorem paid_answers (u : ∀ i, quick (T i) (X i) = true) : Paid F a₀ (fun i => answers (T i) (X i)) U := by
  let j i := Consent.job (T i) (X i)
  let D i := fee δ (T i) (X i)
  let B i := window (T i) (X i)
  let Q i := duration (T i) (X i)
  have h := budget (δ:=δ) T X
  have w := Paid.input (F:=F) (a:=a₀) (T:=D)
  have z := w.fst.seq ((Consent.paid_job T X).mono (fun _ => work_le))
  have c := (z.pair (w.snd.pair (w.fst.seq (paid_window T X)))).seq (Window.fixed_sizes j V B h)
  have k := (c.pair (w.fst.seq (paid_duration T X))).seq
    (Window.query j V (fun i => Window.height (j i) (B i))
      (fun i => Window.columns (j i) (B i)) B Q)
  exact k.seq ((Window.paid_measure (fun i => (a i).setup) (fun i => (a i).order) d).mono
    (fun i => by
      change Consent.invoice δ (T i) (X i) (window (T i) (X i)) (duration (T i) (X i)) ≤ _
      rw [duration,ite_eq_left (u i)]
      exact invoice))

omit d a
local notation "a₁" => fun i => ((d₀) i, answers (T i) (X i))

theorem paid_bids : Paid F a₁ (fun i => bids (T i) (X i)) U := by
  have w := Paid.input (F:=F) (a:=a₁) (T:=U)
  have g := w.fst.seq (paid_atlas T X)
  have q := w.fst.seq (paid_vote T X)
  have j := w.snd
  let Y := ℕ × Bool × Mem Bool
  have y := Fixed.var (F:=F) (X:=Y × ℕ)
  have f := (y.fst.snd.snd.get y.snd).branch
    (y.fst.snd.fst.branch (.num 1) (.num 0)) (.num 0)
  have x := (g.fst.pair q).seq (Fixed.left.payTab (.num 0) f _ (budget T X)
    (fun i => (square T X).line i (width_lt T X i).le))
  exact (q.fst.pair (x.pair j)).thenFixed (Fixed.left.branch Fixed.right.fst Fixed.right.snd)
    (budget T X)

theorem paid_strength : Paid F a₁ (fun i => strength (T i) (X i)) U := by
  have w := Paid.input (F:=F) (a:=a₁) (T:=U)
  have g := w.fst.seq (paid_atlas T X)
  have u := (w.fst.seq ((Consent.paid_job T X).mono (fun _ => work_le))).fst.fst.fst
  let Y := ℕ × Mem ℕ × Mem ℕ
  have y := Fixed.var (F:=F) (X:=Y × ℕ)
  have f := (Fixed.num 2).times (y.fst.snd.fst.get (y.fst.snd.snd.get y.snd))
  exact (u.pair ((paid_bids T X).pair g.snd.fst)).seq
    (Fixed.left.payTab (.num 0) f _ (budget T X)
      (fun i => (square T X).line i (rows_lt T X i).le))

end Glide
end NR15.Root.High
