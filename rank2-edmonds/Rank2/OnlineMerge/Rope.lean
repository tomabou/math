import Rank2.Merge.RopeBounds
import Rank2.OnlineFast.Round

/-! Balanced products of constant-order polynomial matrices. A
nonrecursive table with at least one entry pays for the two recursive
calls' control overhead. -/
set_option autoImplicit false
namespace Rank2.OnlineMerge
open Online Merge Fast OnlineFast
variable {r d k j m n a : ℕ}

noncomputable def rope (j d r k : ℕ) : (n : ℕ) → Dyad n → Rope d r k n :=
  bisect (R:=fun n _ => Rope d r k n) (fun _ => Merge.singleton d r k)
    (fun n _ ih => Merge.join (ih ()) (OnlineFast.multiply j d (k*n)))

def castTile (r : ℕ) (e : n=m) : EC (coerceTile r e) a 1 := by subst m;exact EC.arg

@[macro_inline] def joinEC {p : Rope d r k n} (hj : 2 ≤ j) (x : EC p 512 8) :
    EC (Merge.join p (OnlineFast.multiply j d (k*n))) 512 7 := by
  unfold Merge.join
  apply EC.thenWork (d:=256) (a:=64) (b:=64)
  · emit_ec [x]
  · emit_ec [convRun hj,@castTile]
  · unfold cross
    apply AtLeast.weaken (AtLeast.seq (AtLeast.tab _) (AtLeast.none _))
    simp only [Pos,Fintype.card_prod,Fintype.card_fin,Nat.add_zero]
    exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  · decide
  · decide

def ropeEC (hj : 2 ≤ j) (d r k : ℕ) : ∀ n hn, EC (rope j d r k n hn) 512 8 :=
  bisect (R:=fun n hn => EC (rope j d r k n hn) 512 8)
    (fun _ => by
      rw [rope,bisect_one]
      exact (show EC (Merge.singleton d r k) 512 7 by emit_ec [@castTile]).control)
    (fun i hi ih => (joinEC hj (ih ())).control.adjust (by
      unfold rope; rw [bisect_two _ _ hi]))

end Rank2.OnlineMerge
