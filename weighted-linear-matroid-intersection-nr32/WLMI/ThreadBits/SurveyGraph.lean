import WLMI.ThreadBits.SurveyScale
import WLMI.ThreadBits.SurveyFields
import WLMI.ThreadBits.SurveySearch
import WLMI.ColorHeight.FarPlain

/-! # Executing the actual graph builder, search, and restoration -/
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


open Twin (pair vec same)

abbrev data (A : Twin.Link K K) (n d : ℕ) : Twin.Link (Recover.Data K n d) (Recover.Data K n d) :=
  pair (pair (vec (Fin n) (vec (Fin d) A)) (vec (Fin n) (vec (Fin d) A)))
    (pair (pair (vec (Fin n) same) (pair (vec (Fin n) same) (vec (Fin n) same)))
      (pair (pair (vec (Fin n) A) (vec (Fin n) A)) (pair same same)))

theorem distances (L : Laws C) (R : RunsPair C) (G : Three.Gear n N h k) (l : ℕ)
    (x : Recover.Data K n d) (hx : Sized C b ((data (shadow C) n d).repr x)) :
    JTrace C (square C b+seekCost n N h k) (Recover.distances G d l)
      ((data C.link n d).repr x) := by
  have ht := mixedJet L R Recover.build (Twin.Proofs.WLMI.Recover.build (shadow C))
    (build L R) (Twin.Proofs.WLMI.Three.seek G K K (shadow C) (Recover.plane d) l)
    (seek G _ _) x hx
  have he : convert C (data (shadow C) n d) = data C.link n d := by
    simp only [data,convert_pair,convert_vec,convert_base]
    rfl
  apply JTrace.follow Recover.fetchCode _ (fun _ => C.free rfl)
  rw [← he]
  exact ht

theorem back (hn : 0 < n) :
    plain (tree (Recover.backCode (K:=K) (r:=r) (l:=l) hn).program) := by
  apply fork rfl
  exact fork (cat rfl (Orders.lex hn)) rfl

theorem name (hn : 0 < n) :
    plain (tree (Far.nameCode (K:=K) (l:=l) hn).program) := by
  apply PivotBits.TraceCheck.cat
  · exact fork rfl (fork rfl (cat rfl (Orders.ordering hn)))
  · apply Orders.color
    apply PivotBits.TraceCheck.cat _ rfl
    apply fork rfl
    apply PivotBits.TraceCheck.cat _ rfl
    apply PivotBits.TraceCheck.cat rfl
    apply ThreadBits.Orders.bisect
    rfl

end WLMI.ThreadBits.Scanning
