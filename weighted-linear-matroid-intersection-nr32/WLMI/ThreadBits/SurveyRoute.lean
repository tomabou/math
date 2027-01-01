import WLMI.ThreadBits.SurveySearch

/-! # Both halves of one pass of the portal solver -/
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


def portalCost (N h k : ℕ) := 10000 * (N+1)^3 * (h+1) * (k+1)

theorem cost_le (G : Three.Gear n N h k) :
    seekCost n N h k + h + 1 ≤ portalCost N h k := by
  apply le_trans (b:=seekCost N N h k+h+1)
  · have hn : n ≤ N := by have := G.space; omega
    unfold seekCost; gcongr
  · unfold seekCost cost portalCost; ring_nf; omega

theorem minCode : clean (tree (Half.minCode (K:=K) (r:=n)).program) := by
  apply clean.option rfl rfl
  rw [Start.uncast]
  · rfl
  · funext z; simp only [min_def]

theorem repair {A : Near.Oracle K d n N h l} (H : Protocol A) :
    Easy (tree (Half.renewCode (n:=m) A).program) h := by
  apply Easy.seq (l:=0)
  · exact Easy.snd rfl (Easy.after rfl H.load)
  · exact Easy.table (Easy.before (Easy.snd rfl (Easy.snd rfl (Easy.after rfl H.ask))) minCode)

theorem renew (G : Three.Gear n N h k) (d l : ℕ) :
    Easy (tree ((Jet.toss (Half.renewCode (n:=n+n)
      (Portal.rows (K:=K) (d:=d) (l:=l) G))).input Portal.prepare).carry.body) h := by
  have H : Protocol (Portal.rows (K:=K) (d:=d) (l:=l) G) :=
    oracle G.pos (by have := G.space; omega) (by have := G.height; omega)
  apply Easy.snd rfl
  apply Easy.after rfl
  exact Easy.after rfl (repair H)

theorem graph (G : Three.Gear n N h k) (d : ℕ) :
    clean (tree (Portal.netCode (K:=K) (d:=d) G).program) :=
  clean.seq (clean.pair (clean.seq rfl (Orders.scatter
    (Buffers.balanced h (by have := G.pos; omega) (by have := G.height; omega)))) rfl) rfl

theorem solve (G : Three.Gear n N h k) (d l : ℕ) :
    Easy (tree (Portal.solve (K:=K) G d l).body) (seekCost n N h k) :=
  Easy.before (Easy.snd rfl
    (Easy.after (clean.pair (clean.seq rfl (graph G d)) rfl) (seek G d l))) rfl

theorem middle (G : Three.Gear n N h k) (d l : ℕ) :
    Easy (tree ((((Portal.solve (K:=K) G d l).input Portal.initialCode).carry.applyB
      Portal.middleCode).body)) (seekCost n N h k) :=
  Easy.before (Easy.snd rfl (Easy.after rfl (solve G d l))) rfl

end WLMI.ThreadBits.Scanning
