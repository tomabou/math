import WLMI.ThreadBits.SurveySketch
/-! # Actual balanced forest and masking routines -/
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


theorem transport (hn : m=n) (ha : a=a')
    {e : Forest (Near.plane (K:=K) (d:=d)) m l a b u =
         Forest (Near.plane (K:=K) (d:=d)) n l a' b u}
    {B : Forest (Near.plane (K:=K) (d:=d)) n l a' b u} (h : Sound B k) :
    Sound (e.mpr B) k := by
  subst n a'
  exact h

theorem balanced (l k : ℕ) (hp : 0 < m) (hm : m ≤ 2^k) :
    Sound (Sketch.balanced (Near.plane (K:=K) (d:=d)) l k hp hm) k := by
  induction k generalizing m with
  | zero =>
    have : m = 1 := by rw [pow_zero] at hm; omega
    subst m
    exact (singleton l _).limit _ _ _
  | succ k ih =>
    by_cases hn : m = 1
    · subst m
      exact (singleton l _).limit _ _ _
    · rw [pow_succ] at hm
      let c := m/2
      let e := m-c
      have ec : 0 < c := by unfold c; omega
      have ee : 0 < e := by unfold e c; omega
      have hc : c ≤ 2^k := by unfold c; omega
      have he : e ≤ 2^k := by unfold e c; omega
      have hx : m = c+e := by unfold e c; omega
      have p := combine (ih ec hc) (ih ee he) ec ee
      unfold Sketch.balanced
      simp only [Nat.recAux,dite_eq_right hn]
      apply transport hx (congrArg (fun w => cost (1+d*40) l (k+1)*w) hx)
      exact p.limit _ _ _

theorem Sound.load (ha : Sound A k) (hm : m ≤ n) (hn : 0 < n) :
    Easy (tree (Sketch.loadCode A hm hn).program) k :=
  Easy.snd rfl (Easy.after rfl ha.make)

theorem Sound.erase (ha : Sound A k) : Easy (tree (Sketch.eraseCode A).program) k :=
  Easy.snd rfl (Easy.after rfl ha.change)

theorem Sound.pick (ha : Sound A k) : Easy (tree (Sketch.pickCode A).program) 0 :=
  Easy.option (Easy.after rfl ha.lookup) (.free rfl) (.free rfl)

end WLMI.ThreadBits.Scanning.Forests
