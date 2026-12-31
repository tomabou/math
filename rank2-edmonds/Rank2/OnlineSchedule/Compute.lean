import Rank2.OnlineSchedule.Install

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineSchedule
open Online Online.Ordinal
open Forest Forest.Epoch OnlineDelay MM
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {p t l : ℕ} {f : Rates} {j : Design m n p} {s : Bool}
    {h : Hardware} {β x : ℝ}

theorem withSetup {z : ℕ} (h : Credit N c b w a)
    (hu : z+16 ≤ 8192*limit (width m)) :
    Credit N c (b+limit (width m)) w (z+16+a) := by
  unfold Credit
  rw [← Nat.add_assoc,Nat.add_mul (c*w+b),Nat.add_comm _ a]
  apply Nat.add_le_add h
  exact hu.trans (by
    rw [Nat.mul_comm 8192]
    exact Nat.mul_le_mul_left _ ((by decide : 8192 ≤ 16384).trans (rate_large _)))

@[macro_inline] def Kit.compute {u : Code A B} {c₁ : ℕ}
    (k : Kit f h s β x c₁ t) (a : ℕ) (v : Placed h s β x a l j)
    (e : Blueprint f j c₁ t → EC u c b) :
    EC u c (b+limit (width m)) where
  run g x :=
    let r := sizes k.pair m
    let d := (e (install k a v r.val rfl)).run g x
    ⟨d.val,r.work+16+d.work,d.peak⟩
  ok := by
    intro K _ _ N g x y hx
    have hv := (e (install k a v _ rfl)).ok g hx
    exact ⟨hv.rep,hv.peak,withSetup hv.paid (sizes_ok k.pair m).2.1⟩
  same := by
    intro K _ _ g g' x
    have hs := (e (install k a v _ rfl)).same g g' x
    exact ⟨hs.1,congrArg ((sizes k.pair m).work+16+·) hs.2⟩

universe u
@[macro_inline] def Kit.flow {ι : Type u} {V : ι → Wire} {u : Flow A V}
    {view : I → ι} {c₁ : ℕ}
    (k : Kit f h s β x c₁ t) (a : ℕ) (v : Placed h s β x a l j)
    (e : Blueprint f j c₁ t → FF' u view c b) :
    FF' u view c (b+limit (width m)) where
  run g x :=
    let r := sizes k.pair m
    let d := (e (install k a v r.val rfl)).run g x
    ⟨d.val,r.work+16+d.work,d.peak⟩
  ok := by
    intro K _ _ N g x y hx
    cases (e (install k a v _ rfl)).ok g hx with
    | fail he hv hh => exact .fail he hv (withSetup hh (sizes_ok k.pair m).2.1)
    | send he hv hr hh => exact .send he hv hr (withSetup hh (sizes_ok k.pair m).2.1)
  same := by
    intro K _ _ g g' x
    have hs := (e (install k a v _ rfl)).same g g' x
    exact ⟨hs.1,congrArg ((sizes k.pair m).work+16+·) hs.2⟩

end Rank2.OnlineSchedule

