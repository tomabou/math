import WLMI.ThreadBits.SurveyFee
import WLMI.ThreadBits.Reports

/-! # The charge certificate at every level of the large-ratio solver -/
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

open WLMI.Flag.Tiers

theorem combine (X : Type) (hn : 0 < n) :
    plain (tree (Far.combine (K:=K) (X:=X) hn).program) :=
  fork rfl (fork (cat rfl (ThreadBits.Orders.lex hn)) rfl)

theorem level {O : Origin K (samples L) r} {F : Sharp} {M : MM.Shapes} {S : MM.Square}
    {Z : Spine.Supply} (laws : Laws C) (R : RunsPair C) (H : FitLaws C)
    (ho : Roots C O i) (hf : fee F i ≤ j) :
    ∀ {n u J B} (p : Skin.Long.Rates F Z M S L B) (e : Skin.Long.Region n r u J L)
      (d : ℕ), n ≤ i → Equipped C O j i (p.tools e d) := by
  intro n u J B p e d hn
  rw [fee,max_le_iff,max_le_iff,max_le_iff] at hf
  have hx := ho.width
  unfold samples at hx
  have hj : J ≤ i := by have := e.high; omega
  have hi : i ≤ j := by
    have hz := hf.1
    unfold ThreadBits.Fitting.fee at hz
    omega
  have hp : stride L ≤ j := by unfold stride; omega
  have ht := Wide.nearReturning C laws F e.hr n
  have hq := select C laws F e.hr e.pos
  obtain ⟨hs,hr⟩ := matrix_le ho hn hf.2.1
  have hb := (Nat.add_le_add_right (aggregates_le ho hn) 1).trans hf.2.2.1
  have hd := (recovery_le ho hn e.pos).trans hf.2.2.2
  refine ⟨initial (B:=e.room_draw) laws H ho ht hq e.cut_le hj hn hf.1 hr,
    plot (B:=e.room_draw) laws H ho ht hq hp hj hn hf.1 hr,
    sew laws R ho ht.toReady (Three.gear e.pos) hs hb hd,
    fun X => combine X e.pos,?_,?_,?_,?_⟩
  · exact ranks_far (Skin.Local.nearSelect F e.hr e.pos) (Skin.Local.nearKit F e.hr n)
      (Three.gear e.pos) e.room_draw e.cut_le (e.planning (d+1)) e.letters (capacity hn)
  · exact O.farPlot (Skin.Local.nearSelect F e.hr e.pos) (Skin.Local.nearKit F e.hr n)
      (Three.gear e.pos) e.room_draw e.cut_le (e.planning (d+1)) e.letters
  · simp only [Long.plan]; omega
  · simp only [Long.plan]; omega

end WLMI.ThreadBits.Scanning
