import Rank2.OnlineFast.Speed
import Rank2.OnlineFast.Halving
import Rank2.Fast.Product

/-! The same size-driven split is used to construct the reference tree and
to run the online closure. The two child references may share code, but
their costs are both included. -/
set_option autoImplicit false
namespace Rank2.OnlineFast
open Online Fast
variable {d k c m n u : ℕ}

theorem read_mul (k d n : ℕ) : AtLeast (multiply k d n) n := by
  unfold multiply
  split
  · exact read_length _ _ _
  · apply AtLeast.weaken (AtLeast.tab _)
    rw [Fintype.card_fin]
    omega

def castEC (e : n=m) : EC (Fast.cast e) u 1 := by subst m;exact EC.arg

def convRun (hk : 2 ≤ k) (d n : ℕ) (hu : 129 ≤ u) :
    EC (multiply k d n) u 51 := (convEC k d n hk).mono hu le_rfl

noncomputable def build (k d c : ℕ) : (n : ℕ) → Dyad n → Tree d c n :=
  bisect (R:=fun n _ => Tree d c n) (fun _ => root d c)
    (fun n _ ih => glue (ih ()) (multiply k d (c*n)))

@[macro_inline] def glueEC {p : Tree d c n} (hk : 2 ≤ k) (hc : 0 < c) (hn : Dyad n)
    (x : EC p 512 8) : EC (glue p (multiply k d (c*n))) 512 7 := by
  unfold glue
  apply EC.thenWork (d:=129) (a:=64) (b:=60)
  · emit_ec [x]
  · emit_ec [convRun hk,@castEC]
  · apply AtLeast.weaken (AtLeast.seq (read_mul _ _ _) (AtLeast.none _))
    exact Nat.le_add_right _ _ |>.trans' (Nat.mul_pos hc hn.pos)
  · decide
  · decide

def buildEC (k d c : ℕ) (hk : 2 ≤ k) (hc : 0 < c) :
    ∀ n hn, EC (build k d c n hn) 512 8 :=
  bisect (R:=fun n hn => EC (build k d c n hn) 512 8)
    (fun _ => by
      rw [build,bisect_one]
      exact (show EC (root d c) 512 7 by emit_ec [@castEC]).control)
    (fun i hi ih => (glueEC hk hc hi (ih ())).control.adjust (by
      unfold build; rw [bisect_two]))

end Rank2.OnlineFast
