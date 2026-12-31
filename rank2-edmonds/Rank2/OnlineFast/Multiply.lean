import Rank2.OnlineFast.Schedule
import Rank2.UniformExtension.Seven

/-! An executable convolution at every length; the inverse needed for
interpolation has order determined by the fixed radix alone. -/
set_option autoImplicit false
namespace Rank2.OnlineFast
open Online Fast UniformExtension
variable {k n d t m : ℕ}

noncomputable def invert (k : ℕ) : Inv k :=
  Online.Ordinal.inverse blocks (2*k) (Fin (2*k)) (Fin (2*k))

def invertEC (k : ℕ) : EC (invert k) 128 0 :=
  Online.Ordinal.gauss blocks (2*k) (by apply of_decide_eq_true;rfl)

noncomputable def product (hd : 2*k ≤ d) (n t : ℕ) : Conv d n :=
  extend hd (invert k) (tower k t) n

theorem read_length (hd : 2*k ≤ d) (n t : ℕ) : AtLeast (product hd n t) n := by
  unfold product extend
  apply AtLeast.weaken (AtLeast.seq (AtLeast.none _) (AtLeast.seq (AtLeast.none _) (AtLeast.tab _)))
  rw [Fintype.card_fin]
  omega

theorem stretch (hd : 2*k ≤ d) (n : ℕ) (e : span k t = m) :
    extend hd (invert k) (retag e (tower k t)) n = product hd n t := by
  subst m
  rfl

def ready (hd : 2*k ≤ d) (hk : 2 ≤ k) (n : ℕ) :
    EC (product hd n (depth k n)) 129 50 :=
  EC.prepareEq (fun _ => schedule k n)
    (schedule_eq k n) (schedule_work k n) (schedule_peak k n)
    (fun v hv => by
      have ht : v.1 = depth k n := by exact (congrArg Prod.fst hv : v.1 = (depth k n,span k (depth k n)).1)
      have hl : span k v.1 = v.2 := by rw [ht]; exact (congrArg Prod.snd hv).symm
      exact (flex hd (invertEC k) (towerEC k v.1 hk v.2 hl) n).adjust
        ((stretch hd n hl).trans (congrArg (product hd n) ht))) (read_length hd n (depth k n))

noncomputable def multiply (k d n : ℕ) : Conv d n :=
  if h : 2*k ≤ d then product h n (depth k n) else .tab fun _ => .lit false

def convEC (k d n : ℕ) (hk : 2 ≤ k) : EC (multiply k d n) 129 51 :=
  if h : 2*k ≤ d then
    ((ready h hk n).control).adjust (by rw [multiply,dite_eq_left h])
  else
    ((EC.tab (I:=Fin (2*n)) (c:=129) (A:=Args d n) (fun _ => EC.lit false)
      (by apply of_decide_eq_true;rfl)).up (b:=50) (by apply of_decide_eq_true;rfl)).control.adjust
      (by rw [multiply,dite_eq_right h])

end Rank2.OnlineFast

