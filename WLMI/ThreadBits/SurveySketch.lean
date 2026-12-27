import WLMI.ThreadBits.SurveyPath

/-! # Binary sketch trees have additive height at most their depth -/
noncomputable section
namespace WLMI.ThreadBits.Scanning.Forests
open WLMI.Sketch WLMI.Model
open WLMI.Twin (tree)
variable {K : Type} [Field K] [DecidableEq K]
    {k l n m a b d t u a' b' u' j : ℕ}
    {A : Forest (Near.plane (K:=K) (d:=d)) m l a b u}
    {B : Forest (Near.plane (K:=K) (d:=d)) n l a' b' u'}

set_option maxRecDepth 8192
set_option maxHeartbeats 900000


structure Sound (A : Forest (Near.plane (K:=K) (d:=d)) m l a b u) (k : ℕ) : Prop where
  make : Easy (tree A.make.program) k
  change : Easy (tree A.change.program) k
  total : clean (tree A.total.program)
  lookup : Easy (tree A.lookup.program) 0

theorem detect (l : ℕ) :
    Easy (tree (detectCode (l:=l) (Near.plane (K:=K) (d:=d))).program) 0 := by
  apply Easy.ball (.free rfl)
  apply Easy.branch (k:=0) _ (.free rfl) (.free rfl)
  exact Easy.prepared rfl rfl rfl

theorem singleton (l k : ℕ) :
    Sound (Sketch.singleton (l:=l) (Near.plane (K:=K) (d:=d))) k := by
  refine ⟨(Easy.free rfl).mono (Nat.zero_le _),(Easy.free rfl).mono (Nat.zero_le _),rfl,?_⟩
  exact Easy.branch (detect l) (.free rfl) (.free rfl)

theorem Sound.limit (h : Sound A k) (ha : a ≤ a') (hb : b ≤ b') (hu : u ≤ u') :
    Sound (A.limit ha hb hu) k :=
  ⟨h.make,h.change,h.total,h.lookup⟩

theorem node (ha : Sound A k) (hb : Sound B k) :
    Easy (tree (nodeCode A B).program) 1 := by
  apply Easy.fst _ rfl
  apply Easy.after (clean.pair (clean.seq rfl ha.total) (clean.seq rfl hb.total))
  apply Easy.table
  apply Easy.after rfl
  apply Easy.table
  exact Easy.after rfl Easy.add


theorem combine (ha : Sound A k) (hb : Sound B k) (hm : 0 < m) (hn : 0 < n) :
    Sound (Sketch.combine A B hm hn) (k+1) := by
  have hw := node ha hb
  refine ⟨?_,?_,rfl,?_⟩
  · exact Easy.seq (Easy.both (Easy.after rfl ha.make) (Easy.after rfl hb.make)) hw
  · exact Easy.either rfl (Easy.seq (Easy.fst (Easy.after rfl ha.change) rfl) hw)
      (Easy.seq (Easy.snd rfl (Easy.after rfl hb.change)) hw)
  exact Easy.branch (Easy.after (clean.pair rfl (clean.seq rfl ha.total)) (detect l))
    (Easy.option (Easy.after rfl ha.lookup) (.free rfl) (.free rfl))
    (Easy.option (Easy.after rfl hb.lookup) (.free rfl) (.free rfl))

end WLMI.ThreadBits.Scanning.Forests
