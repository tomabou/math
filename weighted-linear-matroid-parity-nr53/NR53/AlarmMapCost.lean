import NR53.AlarmMap

/-! Address maps take linear work on the current explicit partition. There is also a scalar quadratic initialization of the rectangular board, accounted separately. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j r s t w c l d : ℕ}
variable {h : ℕ} {b b' : Bool}
variable {u : Plan} {z : Banks} {P : Clocks} {K : Keys} {x y : Addr}
variable {D D' : ℤ} {r₀ : Addr → Bool}
variable {f : Result} {a₀ : Record} {L : Keys}
open NR53.Front
variable {a : Drive F}
variable {e : Front.Data F} {y₀ : MapData F} {B : Grid F}

variable {a₀' : I → X} {y : X → MapData F} {A : X → Front.Data F}

theorem mapped_cost (l : Fixed F A) (v : Fixed F y) (p : Budget T)
    (w : ∀ i, (((A (a₀' i)).1.2+1:ℕ):ℝ) ≤ T i ∧ (((A (a₀' i)).1.1+1:ℕ):ℝ) ≤ T i) :
    Paid F a₀' (fun i => mapped (A (a₀' i)) (y (a₀' i))) T := by
  have r := Fixed.var (F:=F) (X:=X × ℕ)
  have e := r.fst.seq l
  have k := r.snd.inc (.num 1)
  have g := (r.snd.eq e.fst.snd).by_test (.num 0) k
  have b := (r.snd.eq (.num 0)).by_test (.num 0)
    ((mark_cost (r.fst.seq v) (r.snd.dec (.num 1))).inc (.num 1))
  refine ((l.fst.snd.inc (.num 1)).payTab (.num 0) g a₀' p (fun i => (w i).1)).pair ?_
  exact (l.fst.fst.payTab (.num 0) k a₀' p (fun i =>
    le_trans (by exact_mod_cast Nat.le_succ _) (w i).2)).pair
    ((l.fst.fst.inc (.num 1)).payTab (.num 0) b a₀' p (fun i => (w i).2))

end NR53.Alarm
