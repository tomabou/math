import Rank2.OnlineThin.Pick
import Rank2.Online.Count

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineThin
open Online Online.Ordinal
open Forest Forest.Thin Elim Code Run
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


/-- Use a reserved block of reference work to pay for emitting a list,
constructing an auxiliary set, or setting up the next panel. Only the
actual setup is executed and charged. -/
theorem credit (hw : Credit N c a w k)
    (hp : m ≤ listCost d n) (hn : 1 ≤ n) (hc : a+2*d+1 ≤ c) :
    Credit N c 0 (3*n+w) (m+k+16) := by
  have hv := hp.trans (listCost_rate (show n ≤ N+(3*n+w) by omega))
  have hh := hw.trans (Nat.mul_le_mul_left _ (rate_mono (by omega : N+w ≤ N+(3*n+w))))
  have ht := Nat.le_mul_of_pos_right d hn
  have he := Nat.mul_le_mul_right n hc
  have ha := Nat.le_mul_of_pos_right a hn
  have h₁ : d*(n+1)+(c*w+a)+1 ≤ c*(3*n+w)+0 := by
    rw [Nat.mul_succ,Nat.mul_add c,Nat.mul_left_comm c 3]
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc] at he
    omega
  unfold Credit
  apply le_trans _ (Nat.mul_le_mul_right _ h₁)
  rw [Nat.add_mul _ 1,Nat.one_mul,Nat.add_mul (d*_)]
  exact Nat.add_le_add (Nat.add_le_add hv hh) ((by decide : 16 ≤ 16384).trans (rate_large _))

@[macro_inline] def fund {p : Code A B} {i : I} (t : Unit → Run I) (ht : (t ()).val = i)
    (hw : (t ()).work ≤ listCost d n) (hz : (t ()).peak = 0) (hn : 1 ≤ n)
    (e : ∀ j, j=i → EC p c a) (hc : a+2*d+1 ≤ c) :
    EC (reserve n p) c 0 where
  run h x :=
    let u := t ()
    let v := (e u.val ht).run h x
    ⟨v.val,u.work+v.work+16,max u.peak v.peak⟩
  ok := by
    intro K _ _ N h x y hx
    have hv := (e _ ht).ok h hx
    rw [run_reserve]
    exact ⟨hv.rep.mono (by dsimp;omega),by simp only [hz,Nat.zero_max,hv.peak],
      credit hv.paid hw hn hc⟩
  same := by
    intro K _ _ h g x
    have hu := (e _ ht).same h g x
    exact ⟨hu.1,congrArg (fun w => (t ()).work+w+16) hu.2⟩

theorem reserve_ok [Field K] [DecidableEq K] {p : Code A B} {x : A K} {y : B K}
    {h : K → ℕ} (n : ℕ) (h₁ : Meets (p.run h x) y w H) :
    Meets ((reserve n p).run h x) y (3*n+w) H := by
  rw [run_reserve]
  exact ⟨h₁.1,Nat.add_le_add_left h₁.2.1 _,h₁.2.2⟩

end Rank2.OnlineThin

