import Rank2.OnlineCache.Serve
import Rank2.OnlineRect.Panels
import Rank2.OnlineDelay.Contract

/-! One registered low-rank correction on the retained table and
one call to the delayed access service on exactly the missing set. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineCache
open Online Forest
open Meso Meso.Delay Internal
variable {m p n a s d b k t c h w H : ℕ} {I J T : Type} {A B : Wire}
    {Y Z : Memory m p}

open Polynomial Run Code Meso.Cache Transfer Forest.Stripe
variable [Fintype I] [Fintype J] [Fintype T] {U : Type} [Fintype U]
    [DecidableEq J] [Address I] [Address J]
    {e f : Finset J}

noncomputable def adjust (e f : Finset J)
    (i k : U → J) (j l : T → J)
    (r : OnlineRect.Kernel) (d : ℕ) (o : Update m n p s I J)
    (z : Refill m n p a I J) : Refresh m n p a s I e f :=
  prefetch i k j l (delivered (f:=f)
    (.seq .snd (o.inheritAll e (r.sum I e (Line s) (steps d s))))
    (.seq .fst (z (f \ e))))

theorem adjust_ok (hr : Room m n p b d w H) (hi : Fintype.card I ≤ reach m)
    (hj : Fintype.card J ≤ reach m)
    (i k : U → J) (j l : T → J)
    (hi' : Fintype.card U ≤ 8*b) (hj' : Fintype.card T ≤ 8*b)
    (he : e.card ≤ 8*b) (hf : f.card ≤ 8*b) (hs : s ≤ m)
    {r : OnlineRect.Kernel} (hq : OnlineRect.Inner r (reach m) (8*b) (8*d) w H)
    (o : Update m n p s I J) (z : Refill m n p a I J)
    {K : Type} [Field K] [DecidableEq K] (g : Gauge K) (h : ℕ)
    (A : Held m n p a K) (F : Change m n p s K) (M N : Matrix I J K)
    (c : ℕ) (P P' : ℕ[X])
    (hp : Cache.Rates P P') (hl : Low g h (Change m n p s) F) (ho : o.Holds g h F M N)
    (hm : Small g h M) (hz : Meets ((z (f \ e)).run (height g) A)
      (N.submatrix id Subtype.val) (getW c d w (Fintype.card (f \ e : Finset J)))
      (P.eval (h+H+m))) :
    DeliversRefresh (adjust e f i k j l r d o z) g h A F M N c d w H P' := by
  have h₁ : Fintype.card e ≤ 8*b := by rwa [Fintype.card_coe]
  have h₂ : Fintype.card (Line s) ≤ steps d s * (8*d) :=
    covers hr.pos (by rw [line_size];omega)
  have h₃ := h₁.trans (hr.controls (a := 0) (Nat.zero_le _)).2
  have h₄ : Fintype.card (Line s) ≤ reach m := by rw [line_size]; unfold reach width;omega
  have hu := hq.rated (show s ≤ reach m by unfold reach width;omega) hi h₁ h₂ h₃ h₄
  let old := M.submatrix id (Subtype.val : e → J)
  have ha : Meets ((Code.fst : Code (Job m n p a s I e) _).run (height g) (A,F,old)) A 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hb : Meets ((Code.snd : Code (Job m n p a s I e) _).run (height g) (A,F,old))
      (F,old) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have ha' := seq_meets hb (Update.inherit_ok hl ho hm hu)
  have hb' := seq_meets ha hz
  have ht := delivered_ok (N:=N) (e:=e) (f:=f) i k j l (hi'.trans hr.mul.middle)
    (hj'.trans hr.mul.middle) (hj.trans hr.mul.large) _ ha' hb'
  refine ht.weaken ?_ ?_
  · rw [zero_add,zero_add,Fintype.card_coe]
    exact price hr hi hf _ _ _
  · have := hp m H h s hs
    have hb : h ≤ striped m H h := by unfold striped panelH;omega
    omega

end Rank2.OnlineCache
