import NR15.WP.Base

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


theorem answer_spec {p : Rows}
    (g : DP.Open R V A) (q : Starts V a) (r : Starts V b)
    (v : Only R γ a β) (e : Only R γ b η) (w : Seen (R \ V) γ p)
    (u : Present R a) (l : Present R b) :
    Result.ok R V A a b (answer (p,(β,a),η,b)) := by
  have f := clean_spec (v.start q) w
  have d := clean_spec (e.start r) w
  let z := clean (side p β,a)
  let o := clean (side p η,b)
  change Result.ok R V A a b (solveAt (p,(β,a),η,b) (hi z) (hi o))
  unfold solveAt
  split
  next t => exact base g q v e w u l f d r t
  next ne =>
    split
    next y =>
      have b := apart g q v.1 e.1 u l f d y
      simpa only [Result.ok,z,o,ite_eq_right ((d.nonempty e.1).mp l)] using b
    next y =>
      have b := (apart g r e.1 v.1 l u d f (show hi z < hi o by omega)).swap
      simpa only [Result.ok,z,o,ite_eq_right ((f.nonempty v.1).mp u)] using b

def fare (q : Query F) :=
  max (side q.1 q.2.1.1).1 (side q.1 q.2.2.1).1

theorem quick_answer : Quick F (fare (F:=F)) answer := by
  change Paid F (fun x : Query F => x) answer (fun x => (fare x:ℝ)+1)
  have b := Quick.unit (fare (F:=F))
  let a := fun q : Query F => (side q.1 q.2.1.1,q.2.1.2)
  let e := fun q : Query F => (side q.1 q.2.2.1,q.2.2.2)
  have l (q : Query F) : ((a q).1.1:ℝ) ≤ (fare q:ℝ)+1 :=
    le_trans (Nat.cast_le.mpr (le_max_left _ _)) (le_add_of_nonneg_right zero_le_one)

  have p := (((show Fixed F a by unfold a; circuit).paid _ b).seq
    (quick_clean.app (a:=a) b l)).fst.snd
  have r := (((show Fixed F e by unfold e; circuit).paid _ b).seq
    (quick_clean.app (a:=e) b fun q =>
      le_trans (Nat.cast_le.mpr (le_max_right _ _)) (le_add_of_nonneg_right zero_le_one))).fst.snd
  let i := fun q : Query F => hi (initial q)
  let arg := fun q : Query F => change q (i q-1)
  have t : Fixed F (fun q : Query F × ℕ => change q.1 (q.2-1)) := by circuit
  have z := ((Paid.input.pair p).thenFixed t b).seq
    (quick_blend.app (a:=arg) b l)
  have y : Fixed F (fun q : ℕ × ℕ × Vector F => if q.1 = q.2.1 then (q.1, hi q.2.2)
      else if q.2.1 < q.1 then (q.1,q.2.1) else (q.2.1,q.1)) := by circuit
  exact (p.pair (r.pair z)).thenFixed y b

end NR15.WP
