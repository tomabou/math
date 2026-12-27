import WLMI.ThreadBits.SurveySew
import WLMI.ThreadBits.SurveyFront
import WLMI.ThreadBits.TransferBounds
import WLMI.ThreadBits.LongTerms

/-! # Polynomial charge bound for the survey, search and repair programs -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
namespace WLMI.ThreadBits.Scanning
open History Height LV WLMI.Gauss WLMI.Flag WLMI.Skin Model
open Twin (tree Joint Value)
open PivotBits.TraceCheck (plain cat fork)
variable {K X : Type} [Field K] [DecidableEq K] {C : Machine K}
  {n r l t a b c u J j k g D m i s d e h N L : ℕ}
  {O : Origin K l r} {x y : History.V}

open WLMI.Flag.Tiers WLMI.WeightBits

def network (i : ℕ) :=
  portalCost ((i+2+1)*(2*(4*(i+i)))) (2*(i+2)) (i+2)

def aggregates (i : ℕ) :=
  let b := Transfer.board i
  b+(b+(b+(i+i+i)+i)+i)+i

def recovery (i : ℕ) :=
  let b := aggregates i
  let h := (b+1)+(b+1)+i+i+i
  (h+1)+(h+1)+i + network i

def fee (F : Sharp) (i : ℕ) :=
  max (ThreadBits.Fitting.fee i)
    (max (Transfer.widePrice (a:=1000) (d:=251) F i)
      (max (aggregates i+1) (recovery i)))

theorem aggregates_poly : Poly aggregates := by
  have v {f : ℕ → ℕ} (h : Poly f) := (Transfer.board_poly.add h).add Poly.id
  exact v (v (v ((Poly.id.add Poly.id).add Poly.id)))

theorem network_poly : Poly network := by
  have k := Poly.id.add (Poly.const 2)
  have u := k.add (Poly.const 1)
  have v := u.mul ((Poly.const 2).mul ((Poly.const 4).mul (Poly.id.add Poly.id)))
  have h := ((Poly.const 2).mul k).add (Poly.const 1)
  exact (((Poly.const 10000).mul ((v.add (Poly.const 1)).pow 3)).mul h).mul u

theorem recovery_poly : Poly recovery := by
  have t := aggregates_poly.add (Poly.const 1)
  have h := ((((t.add t).add Poly.id).add Poly.id).add Poly.id).add (Poly.const 1)
  exact ((h.add h).add Poly.id).add network_poly

theorem fee_poly (F : Sharp) : Poly (fee F) :=
  ThreadBits.Fitting.fee_poly.sup
    ((Transfer.wide_poly (a:=1000) (d:=251) F).sup
      ((aggregates_poly.add (Poly.const 1)).sup recovery_poly))

theorem network_le (hn : n ≤ i) (hp : 0 < n) :
    portalCost (Rapid.length (n+n)) (Rapid.depth (n+n)) (Rapid.bins (n+n)) ≤ network i := by
  have h := Rapid.bins_le (capacity hn)
  have e : 2^Rapid.bins (n+n) ≤ 2*(4*(i+i)) :=
    (MM.padded_side (by decide) (show 0 < 4*(n+n) by omega)).trans (by omega)
  unfold Rapid.length Rapid.depth network portalCost
  gcongr


theorem aggregates_le (H : Roots C O i) (hn : n ≤ i) :
    boardAt C n r (heightAt C O i) i ≤ aggregates i := by
  have hb := Transfer.board_le H (by omega : n ≤ 578*i)
  have hd := H.loss
  unfold Wide.boardBits at hb
  unfold aggregates boardAt boardFee plus
  dsimp only
  gcongr

theorem recovery_le (H : Roots C O i) (hn : n ≤ i) (hp : 0 < n) :
    square C (dataFee C n r (heightAt C O i) i) +
      portalCost (Rapid.length (n+n)) (Rapid.depth (n+n)) (Rapid.bins (n+n)) ≤ recovery i := by
  have hb := aggregates_le H hn
  have hd := H.loss
  have hz := network_le hn hp
  unfold recovery dataFee plus square
  dsimp only
  gcongr

theorem matrix_le {F : MM.Family a a a (a+a+d)} (H : Roots C O i) (hn : n ≤ i)
    (hj : Transfer.widePrice F i ≤ j) :
    Wide.buildFee C F n r (heightAt C O i) i ≤ j ∧ redPrice C F r (heightAt C O i) ≤ j := by
  have hn' : n ≤ 578*i := by omega
  have hh := (Transfer.wide_le H hn').trans hj
  have hb : heightAt C O i ≤ Transfer.board i :=
    (le_max_left _ _).trans (Transfer.board_le H hn')
  have hr := Nat.add_le_add H.rank H.rank
  constructor
  · unfold Transfer.wideFee Transfer.firstFee Wide.replyFee at hh
    omega
  · apply le_trans (b:=Transfer.queryPrice F i)
    · exact max_le_max (max_le_max hb (Transfer.inverse_le F H.loss hr hb))
        (Transfer.unit_le F H.loss hr hb)
    · unfold Transfer.widePrice at hj
      omega

end WLMI.ThreadBits.Scanning
