import WLMI.ColorHeight.GuardPass
import WLMI.Recursion.LocalTheorem

/-! # The actual long-digit method for a compact low-rank packet

An overly generous shape certificate u may enlarge the declared price
of a product, but does not alter any instruction. For the clock we may
therefore specialize the certificate to n.
-/
noncomputable section
namespace WLMI.ThreadBits.Digits.Warm
open History Height LV WLMI.Gauss WLMI.Flag WLMI.Skin WLMI.Flag.Tiers
open Twin (tree world)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n r l t a b c u j k g m i s d h N w q o f J : ℕ}
    {O : Origin K (samples J) r}
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

theorem product_same (F : Sharp) (hn : 0 < n) (hr : 0 < r) (hu : n ≤ u^22) (hw : r ≤ u^22)
    (hu' : n ≤ s^22) (hw' : r ≤ s^22) :
    (Skin.Local.product (K:=K) F hn hr hu hw).program =
      (Skin.Local.product (K:=K) F hn hr hu' hw').program := by
  unfold Skin.Local.product
  split <;> rfl

theorem pass_bound (Q : Copanel.Select K n r t) (T : Skin.Kit K n r a)
    (B : MM.Product K n n r b) (D : MM.Product K n n r c) (he : B.program = D.program)
    (G : Three.Gear n N h m) (U : Spine.Kit K n h) (V : Spine.Motor K n r h l) :
    JetTicks (Copanel.pass Q T B G U V) (WarmTime.pass n r h l m N V.rate t a c) := by
  have eq : (Copanel.arrange Q T B).program = (Copanel.arrange Q T D).program := by
    simp only [Copanel.arrange,Copanel.setCode,Copanel.startCode,Copanel.pairCode,
      Copanel.tableCode,Gauss.times,Model.Build.limit,Model.Build.seq,Model.Build.pair,id,he]
  have he' : (Copanel.pass Q T B G U V).body = (Copanel.pass Q T D G U V).body := by
    unfold Copanel.pass Jet.input
    simp only [eq]
  unfold JetTicks
  rw [he']
  exact WarmTime.clock G U V Q T D

def bill (F : Sharp) (Z : Spine.Supply) (n r l : ℕ) :=
  WarmTime.pass n r (Rapid.depth (n+n)) l (Rapid.bins (n+n)) (Rapid.length (n+n))
    (Z.speed n r (Rapid.depth (n+n)) l) (Skin.baseTime (Skin.Local.low F r) (n+r) r)
    (Skin.baseTime (Skin.Local.low F r) n r) (Skin.Local.block F n n)

theorem height (hn : 0 < n) : n+n ≤ 2^Rapid.depth (n+n) := by
  have := (Three.gear hn).height
  omega

theorem large (L : Laws C) (P : Pull C) (D : Ledger C k q w) (R : Roots C O i)
    (F : Sharp) (Z : Spine.Supply) (M : MM.Shapes) (S : MM.Square)
    (e : Skin.Local.Size n r u J) (hd : d ≤ 6)
    (hs : SpineChecks.Paid C (Three.gear e.length) (Spine.kit e.length (height e.length))
      (Skin.Local.tick Z e) (Seats.basisCost C r (heightAt C O i))
      (Seats.tableauCost C n r i (heightAt C O i)) (SpineChecks.count n) f)
    (hf : preparation C F n r i (heightAt C O i) ≤ k) (he : f ≤ k) (hk : k ≤ b)
    (ho : Tiers.digits J ≤ b) (hg : (policy J d).margin ≤ b) (hn : n+n ≤ 2^i)
    (hc : cost q w (span n (bill F Z n r (samples J)) (Tiers.digits J)) ≤ b) :
    SolvedWide C O b i ((Skin.Local.digit_large F Z M S e hd).program (world K)) := by
  let Q := Skin.Local.nearSelect (K:=K) F e.pos e.length
  let T := Skin.Local.nearKit (K:=K) F e.pos n
  let G := Three.gear e.length
  let U := Spine.kit (K:=K) e.length (height e.length)
  let V := Skin.Local.tick (K:=K) Z e
  let B := Skin.Local.product (K:=K) F e.length e.pos e.width (e.big.trans e.width)
  have hx : n ≤ n^22 := Nat.le_self_pow (by decide) _
  let B' := Skin.Local.product (K:=K) F e.length e.pos hx (e.big.trans hx)
  change SolvedWide C O b i (Copanel.call Q T B G U V (Tiers.digits J) (policy J d).margin)
  have hB : Seats.LastMirror C B :=
    Twin.Proofs.WLMI.Skin.Local.product C.link F e.length e.pos e.width (e.big.trans e.width)
  have ht := pass_bound Q T B B' (product_same F e.length e.pos e.width (e.big.trans e.width)
    hx (e.big.trans hx)) G U V
  apply call L P D R Q T B G U V (Wide.nearReturning C L F e.pos n)
    (Scanning.select C L F e.pos e.length) hB _ _ hs he _ _ hk ho hg hn ht hc
  · apply last
    exact (Nat.le_add_left ..).trans hf
  · exact (Nat.le_add_right ..).trans hf

end WLMI.ThreadBits.Digits.Warm
