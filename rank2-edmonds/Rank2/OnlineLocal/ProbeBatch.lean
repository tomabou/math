import Rank2.OnlineLocal.ProbeIndex
import Rank2.OnlineLocal.Append
import Rank2.OnlineLocal.Offset

/-! A batch is charged per comparison started, not per abstract
position. The empty list and successful exit return immediately. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Block
open Online Keys.Tree Keys.Tree.Permit Large
variable {m n a b c d : ℕ} {A : Wire} {q : Line m → Code A Flag}
    {v : Code A Scalar} {r : Code A ((tree m).Bank n)}

theorem starts {l r : Keys.Tree (Line m)} (q : Line m → Code A Flag)
    (i j : Fin n) (p : Code A ((fork l r).Input n)) :
    Must (probe i j q (fork l r) p) 1 := by
  rw [probe]
  exact Must.start _ _

theorem begins (q : Line m → Code A Flag) (i j : Fin n) (v : Code A Scalar)
    (r : Code A ((tree m).Bank n)) :
    Must (once (tree m) q i j v r) 1 := by
  unfold once Flow.runOn
  apply Must.bind
  apply Must.keep
  apply Must.pre
  exact starts (l:=part m (Nat.log 2 (2*m)) 0)
    (r:=part m (Nat.log 2 (2*m)) (0+2^Nat.log 2 (2*m))) _ _ _ _

@[macro_inline] def onceAt (f : ∀ e, EC (q e) c d) (i j : Fin n)
    (ev : EC v c a) (er : EC r c b)
    (hc : d + price (2*m) + 384 ≤ c) :
    EF (once (tree m) q i j v r) c (a+b+2*price (2*m)+16) := by
  let u := (root m).val
  have he : u.1 = levels m := by simp [u,root_value]
  have hs : u.2 = 2^u.1 := by simp [u,root_value]
  have hr : 2*1+16*u.1+(1+d+1)+256 ≤ c := by
    rw [he];have := height m;unfold price at hc;omega
  revert r
  unfold tree
  rw [←he]
  intro r er
  let z := guarded i j (b:=0)
    (q:=fun e => Code.seq (Code.fst (B:=(part m u.1 0).Input n)) (q e))
    (c:=c) (d:=1+d+1) (fun e => EC.seq .fst (f e)) hs hr EC.snd
  exact ((EF'.charge _ (root_cost m) z).onData (EC.pair .arg (.pair ev er))).pad (by omega)

variable {I : Type} {x y : I → Fin n} {val : I → Code A Scalar}

@[macro_inline] def batchAt
    (one : ∀ k, EF (once (tree m) q (x k) (y k) (val k) r) c a)
    (l : List I) :
    EF (batch (tree m) q x y val r l) (c+a+2) 1 := by
  refine OnlineLocal.traverse
    (P:=fun s => EF (batch (tree m) q x y val r s) (c+a+2) 1)
    (fun _ => by rw [batch];exact EF.ret none) (fun k s ih => ?_) l
  rw [batch]
  refine EF'.offset (one k) (out:=id) (r:=1) (fun i => ?_) (Must.pays (begins _ _ _ _ _))
    (by omega) (by omega)
  cases i with
  | none => exact ih ()
  | some j => exact EF.ret (some j)

end Rank2.OnlineLocal.Block
