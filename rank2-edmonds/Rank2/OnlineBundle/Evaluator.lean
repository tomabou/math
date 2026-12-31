import Rank2.OnlineBundle.Family

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineBundle
open Online
open Forest Code Run
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


variable {V : ℕ → Wire} {P : ∀ i, Code A (V i)}
    {o i h : ℕ} {x : A K} {y : ∀ i, (V i) K}

theorem half {t : ℕ} (ht : t = 2^(h+1)) : t/2 = 2^h := by
  rw [ht,pow_succ,Nat.mul_div_cancel _ (by decide)]

def extra (a h : ℕ) := 2^h*(a+2)-1

theorem extra_le (a h : ℕ) : extra a h + extra a h + 1 ≤ extra a (h+1) := by
  have hh : 0 < 2^h*(a+2) := by positivity
  unfold extra
  rw [pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc]
  omega

@[macro_inline] def bundleEC (e : ∀ i, EC (P i) c a)
    (h t o : ℕ) (ht : t = 2^h) :
    EC (bundle P h o) c (extra a h) :=
  descend (P:=fun h => ∀ t o, t = 2^h → EC (bundle P h o) c (extra a h))
    (fun _ _ o _ => (e o).mono le_rfl (by unfold extra;rw [pow_zero,one_mul];omega))
    (fun h ih t o ht => by
      let r := ih () (t/2) (o+t/2) (half ht)
      have hr : EC (bundle P h (o+2^h)) c (extra a h) :=
        Eq.mp (congrArg (fun z => EC (bundle P h (o+z)) c (extra a h)) (half ht)) r
      exact ((ih () _ o (half ht)).pair hr).mono le_rfl (extra_le ..)) h t o ht

@[macro_inline] def getEC (i h t o : ℕ) (ht : t = 2^h) (hl : o ≤ i) (hu : i < o+2^h) :
    EC (get V i h o hl hu) c (2*h+1) :=
  descend (P:=fun h => ∀ t o, t = 2^h → ∀ (hl : o ≤ i) (hu : i < o+2^h),
    EC (get V i h o hl hu) c (2*h+1))
    (fun _ t o _ hl hu => by
      have he : o = i := by rw [pow_zero] at hu;omega
      subst o
      exact EC.arg)
    (fun h ih t o ht hl hu => by
      have hh := half ht
      if he : i < o+t/2 then
        have hs : i < o+2^h := by omega
        rw [get,dite_eq_left hs]
        exact (EC.fst.seq (ih () (t/2) o hh hl hs)).mono le_rfl (by omega)
      else
        have hs : ¬ i < o+2^h := by omega
        rw [get,dite_eq_right hs]
        have hr := ih () (t/2) (o+t/2) hh
        rw [hh] at hr
        exact (EC.snd.seq (hr (by omega) (by rw [pow_succ] at hu;omega))).mono le_rfl (by omega)) h t o ht hl hu

end Rank2.OnlineBundle

