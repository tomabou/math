import Rank2.UniformForest.Sequence
import Rank2.OnlineFast.Schedule

set_option autoImplicit false
namespace Rank2.OnlineBristle
open Online Online.Ordinal
open Forest
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


structure Shape (m : ℕ) where
  height : ℕ
  size : ℕ
  heq : height = OnlineFast.depth 2 m
  seq : size = 2^height

theorem Shape.bound (s : Shape m) : s.height ≤ limit m := by
  rw [s.heq]
  by_cases hm : m = 0
  · subst m;decide
  rw [OnlineFast.depth_eq (by decide) (Nat.pos_of_ne_zero hm)]
  unfold limit
  omega

theorem Shape.work (m : ℕ) : (OnlineFast.schedule 2 m).work+16 ≤ 16384*(m+1) := by
  have h : (OnlineFast.schedule 2 m).work ≤ 16*m+8 :=
    (OnlineFast.climb_spec 2 m m 1).2.2.1
  omega

def Shape.fromPair (m : ℕ) (q : ℕ × ℕ) (h : q = (OnlineFast.schedule 2 m).val) : Shape m :=
  ⟨q.1,q.2,by subst q;rfl,by
    subst q;rw [OnlineFast.schedule_eq,OnlineFast.span_pow]⟩

universe u
variable {ι : Type u} {V : ι → Wire} {f : Flow A V} {view : I → ι}

theorem paid {t : ℕ} (h : Credit N c b w t) (hm : a ≤ 16384*(m+1)) :
    Credit N c (b+(m+1)) w (a+t) := by
  unfold Credit
  rw [← Nat.add_assoc,Nat.add_mul (c*w+b),Nat.add_comm a]
  exact Nat.add_le_add h (hm.trans (by
    rw [Nat.mul_comm 16384]
    exact Nat.mul_le_mul_left _ (rate_large _)))

@[macro_inline] def prepay (m : ℕ) (t : Unit → Run J)
    (hw : (t ()).work+16 ≤ 16384*(m+1)) (hz : (t ()).peak = 0)
    (e : ∀ j, j=(t ()).val → FF' f view c b) : FF' f view c (b+(m+1)) where
  run h x :=
    let u := t ()
    let v := (e u.val rfl).run h x
    ⟨v.val,u.work+16+v.work,max u.peak v.peak⟩
  ok := by
    intro K _ _ N h x y hx
    cases (e _ rfl).ok h hx with
    | fail he hv hh =>
      exact .fail he (by simp only [hz,Nat.zero_max];exact hv) (paid hh hw)
    | send he hv hr hh =>
      exact .send he (by simp only [hz,Nat.zero_max];exact hv) hr (paid hh hw)
  same := by
    intro K _ _ h g x
    have hs := (e _ rfl).same h g x
    exact ⟨hs.1,congrArg ((t ()).work+16+·) hs.2⟩

@[macro_inline] def setup (m : ℕ) (e : Shape m → FF' f view c b) :
    FF' f view c (b+(m+1)) :=
  prepay m (fun _ => OnlineFast.schedule 2 m) (Shape.work m)
    (OnlineFast.schedule_peak ..) fun j hj => e (Shape.fromPair m j hj)

end Rank2.OnlineBristle

