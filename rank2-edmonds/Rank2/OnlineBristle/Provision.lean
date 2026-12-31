import Rank2.OnlineThin.Grant

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineBristle
open Online Online.Ordinal
open Forest OnlineThin
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


universe u
variable {ι : Type u} {V : ι → Wire} {view : T → ι} {p : Flow A V}
theorem charge (hu : Credit N c a w k) (hp : m ≤ listCost d n) (hc : d ≤ c) :
    Credit N c (a+d+1) (3*n+w) (m+k+16) := by
  have hv := hp.trans (listCost_rate (show n ≤ N+(3*n+w) by omega))
  have hh := hu.trans (Nat.mul_le_mul_left _ (rate_mono (by omega : N+w ≤ N+(3*n+w))))
  have ht : d*(n+1)+(c*w+a)+1 ≤ c*(3*n+w)+(a+d+1) := by
    rw [Nat.mul_succ,Nat.mul_add c,Nat.mul_left_comm c 3]
    have := Nat.mul_le_mul_right n hc
    omega
  unfold Credit
  apply le_trans _ (Nat.mul_le_mul_right _ ht)
  rw [Nat.add_mul _ 1,Nat.one_mul,Nat.add_mul (d*_)]
  exact Nat.add_le_add (Nat.add_le_add hv hh) ((by decide : 16 ≤ 16384).trans (rate_large _))

@[macro_inline] def supply {i : I} (t : Unit → Run I) (ht : (t ()).val = i)
    (hw : (t ()).work ≤ listCost d n) (hz : (t ()).peak = 0)
    (e : ∀ j, j=i → FF' p view c a) (hc : d ≤ c) :
    FF' (grant n p) view c (a+d+1) where
  run h x :=
    let u := t ()
    let v := (e u.val ht).run h x
    ⟨v.val,u.work+v.work+16,max u.peak v.peak⟩
  ok := by
    intro K _ _ N h x y hx
    cases (e _ ht).ok h hx with
    | fail he hv hh =>
      exact .fail he (by simp only [hz,Nat.zero_max];exact grant_trace n hv)
        (charge hh hw hc)
    | send he hv hr hh =>
      exact .send he (by simp only [hz,Nat.zero_max];exact grant_trace n hv)
        (hr.mono (by omega)) (charge hh hw hc)
  same := by
    intro K _ _ h g x
    have hs := (e _ ht).same h g x
    exact ⟨hs.1,congrArg (fun w => (t ()).work+w+16) hs.2⟩


end Rank2.OnlineBristle

