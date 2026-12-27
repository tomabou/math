import WLMI.Height.UsualRound
import WLMI.Height.DropDense
import WLMI.Uniformity.TwinWide

/-! # The guarded wide round with the original caller and child interfaces -/
noncomputable section
namespace WLMI.Height.Local
open Matrix Function WLMI.Gauss WLMI.Flag WLMI.Skin WLMI.Model WLMI.Model.Build WLMI.LV
variable {K : Type} [Field K] [DecidableEq K] {n m r R l t u b c e : ℕ}

def pass (p : Skin.Call K n r l) : Test.WideChild K n r l :=
  p.applyB (Build.some (atom .copy))

def saved (z : Skin.Message K n r l × Option (Skin.Cut K n r)) : Skin.Cut K n r :=
  z.2.getD (z.1.2.1,0)

def savedCode : Build K (@saved K n r l) (200*(n+1)) := by
  apply Build.limit
  · exact getD (atom .snd) (pair (atom .fst).proj₂.proj₁ blank)
  · rw [max_eq_left (by omega)]; omega

variable (T : Kit K (n+m) r t) (i : Fin (n+m)) (U : Lookup K n m u)
def wideCall (p : Skin.Call K n r l) (q e : ℕ) : Skin.Return K (n+m) r l :=
  (Test.roundW T i U (pass p) q e).carry.applyB savedCode

theorem wideCall_cost (p : Skin.Call K n r l) (q e : ℕ) :
    (wideCall T i U p q e).cost ≤ p.cost+20*(n+m+1)*(l+1) :=
  Test.roundW_cost T i U (pass p) q e

variable {s : Alphabet K l} {A : Pack K (n+m) r} {w : Wt (n+m)} {a h : Colors (n+m)}
  {ρ H L M : ℝ} {p : Skin.Call K n r l}

theorem wideCall_ok (q : ℕ)
    (hs : Distinct s) (ht : m+m < 2^l) (ha : Aim (law (view A)) w a H) (hr : 0 ≤ ρ)
    (hw : ∀ j, |tailV (n:=n) (m:=m) w j| ≤ ρ) (hm : 2^q*ρ*(2*n:ℝ) ≤ M)
    (hp : ∀ D : Pack K n r, Aim (law (view D)) (headV (n:=n) (m:=m) w) (headV a) (H+m*ρ) →
      p.Gives l (s,D,headV w,headV h,ρ) b c
        (fun d => Flag.Success (law (view D)) (headV w) (headV a) (headV h) d L (2^e*ρ) M)) :
    (wideCall T i U p q e).Gives l (s,A,w,h,ρ) (Skin.downRisk (n+m)+b)
      (3*Skin.downWork (n+m) l t u q e+c)
      (fun y => Worked (view A) w a h (showCut y)
        (max L ρ) (2^e*ρ+2*ρ) (2^q*ρ-(2^e*ρ+2*ρ))) := by
  have hh := Test.roundW_ok (p:=pass p) (e:=e) (h:=h) (L:=L) (b:=b) (c:=c+4)
    T i U q hs ht ha hr hw hm (by
      intro D hD
      exact (hp D hD).applyB (Build.some (atom .copy)) (fun d hd => ⟨d,rfl,hd⟩))
  apply Jet.Gives.loosen (hh.carry.applyB savedCode ?_) _ le_rfl
  · rintro ⟨x,y⟩ ⟨_,hy⟩
    change Test.accept _ y at hy
    obtain ⟨y,rfl,hv⟩ := hy
    exact hv
  · have hb := T.base
    unfold Skin.downWork
    ring_nf at hb ⊢; omega

end WLMI.Height.Local
end

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

mirror_code WLMI.Height.Test.imageCode
mirror_code WLMI.Height.Test.checkedCode
mirror_code WLMI.Height.Test.rankCode
mirror_code WLMI.Height.Test.upperCode
mirror_code WLMI.Height.Test.blueIdCode
mirror_code WLMI.Height.Test.blueCode
mirror_code WLMI.Height.Test.inverseCode
mirror_code WLMI.Height.Test.downDenseCode
mirror_code WLMI.Height.Test.denseCode
mirror_code WLMI.Height.Test.upDenseCode
mirror_code WLMI.Height.Test.comboCode
mirror_code WLMI.Height.Test.listsCode
mirror_code WLMI.Height.Test.plannedCode
mirror_code WLMI.Height.Test.diagCode
mirror_code WLMI.Height.Test.spotsCode
mirror_code WLMI.Height.Test.checkCode
mirror_code WLMI.Height.Test.wideCode
mirror_code WLMI.Height.Test.upWideCode
mirror_code WLMI.Height.Test.startRankCode
mirror_code WLMI.Height.Test.downWideCode
mirror_code WLMI.Height.Test.keepRankCode
mirror_code WLMI.Height.Test.keepWideCode
mirror_code WLMI.Height.Test.resume
mirror_code WLMI.Height.Test.bind
mirror_code WLMI.Height.Test.tagCode
mirror_code WLMI.Height.Test.retain
mirror_code WLMI.Height.Test.sendDCode
mirror_code WLMI.Height.Test.replyDCode
mirror_code WLMI.Height.Test.sendWCode
mirror_code WLMI.Height.Test.replyWCode
mirror_code WLMI.Height.Test.finishWCode
mirror_code WLMI.Height.Test.roundD
mirror_code WLMI.Height.Test.roundW
mirror_code WLMI.Height.Local.pass
mirror_code WLMI.Height.Local.savedCode
mirror_code WLMI.Height.Local.wideCall
