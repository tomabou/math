import WLMI.ThreadBits.TransferDense
import WLMI.ThreadBits.TransferSort
import WLMI.ThreadBits.TransferWide

/-! # Transfer traces of the actual two CallBound.lift compilers -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace WLMI.ThreadBits
open History Height Height.Flow LV WLMI.Gauss WLMI.Flag WLMI.Skin Model
open Twin (Joint tree world)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n r l t a b c u J j k g D m i s d e q : ℕ}
    {O : Origin K l r} {P Q : Policy}

variable {W : Flag.Range} {d' : ℕ} {F : MM.Family d d d (d+d+d')}

theorem dCompiled (L : Laws C) (h : Roots C O i) (hp : Flag.CallBound s l Q W t b c)
    (T : ∀ o : Twin.World, Glass o.El n a) (hT : coherent% T)
    (hn : 0 < n) (hl : n+n < 2^l) (hf : FitsPolicy P Q n q) (hs : s ≤ n)
    {price : ℕ → ℕ} (ht : Dense.Ready C (T (world K)) price)
    (hc : Dense.charge C price (heightAt C O i) i ≤ j)
    (hq : q ≤ j) (he : Q.error ≤ j)
    (ha : SolvedDense C O j i (hp.program (world K))) :
    SendDense C O j ((hp.lift T hT hn hl hf hs).program (world K)) := by
  suffices hh : ∀ (m : ℕ) (hx : s+m=n),
      SendDense C O j ((hp.liftAt T hT hn hl hf m hx).program (world K))
    from hh (n-s) (Nat.add_sub_of_le hs)
  intro m hx
  subst n
  exact Transfer.dSorted hn (dRound L h (hp.joint (world K) (world K) C.link) ha
    (hT (world K) (world K) C.link) ht hc hq he)


theorem wCompiled (L : Laws C) (h : Roots C O i) (hp : Split.CallBound s r l Q W t b c)
    (T : ∀ o : Twin.World, Kit o.El n r a) (hT : coherent% T)
    (U : ∀ o : Twin.World, Split.Lookups o.El n u)
    (eU : ∀ {s m : ℕ} (he : s+m=n), coherent% (fun o : Twin.World => U o he))
    (hn : 0 < n) (hl : n+n < 2^l) (hf : FitsPolicy P Q n q) (hs : s ≤ n)
    (ht : Wide.Returning C F (T (world K)))
    (hu : ∀ {s m : ℕ} (he : s+m=n), Wide.LookupSafe C (U (world K) he) j)
    (hc : Transfer.wideFee C F O i n ≤ j)
    (hq : q ≤ j) (he : Q.error ≤ j)
    (ha : SolvedWide C O j i (hp.program (world K))) :
    SendWide C O j ((hp.lift T hT U eU hn hl hf hs).program (world K)) := by
  suffices hh : ∀ (m : ℕ) (hx : s+m=n),
      SendWide C O j ((hp.liftAt T hT U eU hn hl hf m hx).program (world K))
    from hh (n-s) (Nat.add_sub_of_le hs)
  intro m hx
  subst n
  exact Transfer.wSorted hn (Transfer.wRound L h ht ⟨0,hn⟩
    (hp.joint (world K) (world K) C.link) ha
    (eU rfl (world K) (world K) C.link) (hu rfl) hc hq he)

theorem farLookup (C : Machine K) {s m n j : ℕ} (he : s+m=n) :
    Wide.LookupSafe C (Far.look (K:=K) he) j := by
  subst n
  exact fun _ => C.free Orders.look

end WLMI.ThreadBits
