import WLMI.ThreadBits.SurveyFactors
import WLMI.ThreadBits.SurveyGraph
import WLMI.ThreadBits.SurveyRoute
import WLMI.ThreadBits.Origin

/-! # The full recovery jet, including failed searches and every candidate memo -/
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


variable {T : Kit K n r t} {F : MM.Family a a a (a+a+d)}

abbrev opening (C : Machine K) (n r l : ℕ) := Twin.pair (Shape.kept C n r l) (Shape.memo n)

def dataFee (C : Machine K) (n r b i : ℕ) := plus C (square C (boardAt C n r b i)) i

theorem info (L : Laws C) (R : RunsPair C) (H : Roots C O i) (ht : Wide.Ready C F T)
    (hn : 0 < n) (hs : Wide.buildFee C F n r (heightAt C O i) i ≤ j)
    (hb : boardAt C n r (heightAt C O i) i+1 ≤ j)
    (x : Recover.In K n r l) (hx : O.wKept x.1) :
    C.safe j (tree (Recover.infoCode (l:=l) T hn).program) ((opening C n r l).repr x) ∧
    Sized C (dataFee C n r (heightAt C O i) i)
      ((data (shadow C) n (r+r)).repr (Recover.info hn x)) := by
  obtain ⟨s,g⟩ := factors L R ht x.1.2.1.1 x.1.2.2.1 hn (H.wide hx.2) hs hb
  constructor
  · apply C.pair
    · apply C.seq (C.free rfl)
      threadOut C
      exact s
    · apply C.seq _ (C.free rfl)
      exact C.free (fork rfl (cat rfl (name hn)))
  · apply Sized.pair g
    obtain ⟨w,hw,hv,hg⟩ := H.letters
    refine ⟨w,hw,hv,?_⟩
    have letters (e : Far.Hue n) :
        Good C w i ((shadow C).repr (Far.distinguish x.1.1 x.2.2.1 e)) := by
      apply shadowGood
      rw [Far.distinguish,hx.1]
      exact hg _
    exact good_prod.mpr ⟨good_prod.mpr ⟨good_array.mpr fun _ => good_real,
      good_prod.mpr ⟨good_array.mpr fun _ => good_real,good_array.mpr fun _ => good_real⟩⟩,
      good_prod.mpr ⟨good_prod.mpr ⟨good_array.mpr fun _ => letters _,good_array.mpr fun _ => letters _⟩,
        good_prod.mpr ⟨good_real,good_real⟩⟩⟩


theorem sew (L : Laws C) (R : RunsPair C) (H : Roots C O i) (ht : Wide.Ready C F T)
    (G : Three.Gear n N h k)
    (hs : Wide.buildFee C F n r (heightAt C O i) i ≤ j)
    (hb : boardAt C n r (heightAt C O i) i+1 ≤ j)
    (hd : square C (dataFee C n r (heightAt C O i) i) + portalCost N h k ≤ j)
    (z : Split.Kept K n r l) (hz : O.wKept z) (v : Memo n) :
    JTrace C j (Recover.sew (l:=l) T G) (.prod ((Shape.kept C n r l).repr z) ((Shape.memo n).repr v)) := by
  obtain ⟨s,g⟩ := info L R H ht G.pos hs hb (z,v) hz
  apply JTrace.follow _ _ (fun _ => C.free (back G.pos))
  apply JTrace.carry
  apply JTrace.input (Recover.infoCode (l:=l) T G.pos) (z,v)
    (Twin.Proofs.WLMI.Recover.infoCode C.link T T ht.mirror G.pos) s
  exact (distances L R G l _ g).mono (by have := cost_le G; omega)

end WLMI.ThreadBits.Scanning
