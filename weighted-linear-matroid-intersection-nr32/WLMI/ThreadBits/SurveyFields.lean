import WLMI.ThreadBits.SurveyMixed
import WLMI.ThreadBits.SurveyPath
import WLMI.ThreadBits.Initial

/-! # Field-factor and direction builders for the recovery graph -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
namespace WLMI.ThreadBits.Scanning
open History Height LV WLMI.Gauss WLMI.Flag WLMI.Skin Model
open Twin (tree Joint Value)
open PivotBits.TraceCheck (plain cat fork)
variable {K X : Type} [Field K] [DecidableEq K] {C : Machine K}
  {n r l t a b c u J j k g D m i s d e h N L : ℕ}
  {O : Origin K l r} {x y : History.V}


theorem Quad.combine {Y : Type} {f : X → Fin m → Y} {g : X → Fin n → Y}
    {p : Build K f a} {q : Build K g b} (L : Laws C) (R : RunsPair C)
    (h : Quad C (tree p.program)) (v : Quad C (tree q.program)) :
    Quad C (tree (Half.combine p q).program) := by
  exact Quad.join L R h v (show clean (tree (Half.concatenate (K:=K) (Y:=Y) (m:=m) (n:=n)).program) from rfl)

theorem fields (L : Laws C) (R : RunsPair C) :
    Quad C (tree (Recover.fieldsCode (K:=K) (n:=n) (r:=r)).program) := by
  apply Quad.after L R rfl
  apply Quad.pair (Quad.free L R rfl)
  apply Quad.table
  refine Quad.combine L R ?_ (Quad.free L R rfl)
  apply Quad.table
  rw [Start.uncast]
  · apply Quad.mul L R
    apply Easy.fst _ rfl
    exact Easy.branch (.free rfl) (Easy.after rfl Easy.sub) (.free rfl)
  · funext z; simp only [Board.active,Board.beta,Board.Y,← zero_sub]

theorem prime (L : Laws C) (R : RunsPair C) :
    Quad C (tree (Recover.primeCode (K:=K) (d:=d)).program) := by
  refine Quad.combine L R ?_ (Quad.free L R rfl)
  refine Quad.combine L R (Quad.free L R rfl) ?_
  apply Quad.table
  exact Quad.mul L R ((Easy.free rfl).mono (Nat.zero_le _))

theorem cross (L : Laws C) (R : RunsPair C) :
    Quad C (tree (Recover.crossCode (K:=K) (d:=d)).program) := by
  refine Quad.combine L R ?_ (Quad.free L R rfl)
  refine Quad.combine L R ?_ (Quad.free L R rfl)
  apply Quad.table
  rw [Start.uncast]
  · exact Quad.mul L R (Easy.fst (Easy.after rfl Easy.sub) rfl)
  · funext z; simp only [Pi.smul_apply,smul_eq_mul,← zero_sub]

theorem build (L : Laws C) (R : RunsPair C) :
    Quad C (tree (Recover.build (K:=K) (n:=n) (d:=d)).program) := by
  apply Quad.pair
  · refine Quad.combine L R ?_ (Quad.free L R rfl)
    refine Quad.combine L R (Quad.free L R rfl) ?_
    exact Quad.table (Quad.pair (Quad.free L R rfl) (Quad.after L R rfl (cross L R)))
  · exact Quad.pair (Quad.free L R rfl) (Quad.pair
      (Quad.table (Quad.pair (Quad.free L R rfl) (Quad.after L R rfl (prime L R)))) (Quad.free L R rfl))

end WLMI.ThreadBits.Scanning
