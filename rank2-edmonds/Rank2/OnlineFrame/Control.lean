import Rank2.OnlineFrame.Relay

/-! Convert a verified table to its total row accessor after paying
for materialization. Runtime adapters retain no chained source views. -/
set_option autoImplicit false
namespace Rank2.OnlineFrame
open Online Forest UniformForest

variable {A B : Wire} {I T : Type} {f : Flow A (fun _ : I => B)} {c a b d n : ℕ}

@[macro_inline] def expose (g : T → I) (e : FF' f g c a) : FF f c (a+1) where
  run h x :=
    let u := e.run h x
    ⟨u.val.map (fun z => ⟨g z.1,z.2⟩),u.work+16,u.peak⟩
  ok := by
    intro K _ _ N h x y hx
    cases e.ok h hx with
    | fail he ht hp =>
      exact .fail (by simp only [he,Option.map_none]) ht (hp.charge (by decide))
    | send he ht hr hp =>
      exact .send (by simp only [he,Option.map_some]) ht hr (hp.charge (by decide))
  same := by
    intro K _ _ h g' x
    simp only [Same,(e.same h g' x).1,(e.same h g' x).2,and_self]

universe u
variable {L : Type u} {V : L → Wire} {view : T → L} {p : Flow A V}

@[macro_inline] def absorb (e : FF' p view c a) (hp : Paid p n)
    (ha : a ≤ b + d*n) : FF' p view (c+d) b where
  run := e.run
  ok := by
    intro K _ _ N h x y hx
    cases e.ok h hx with
    | fail he ht hw => exact .fail he ht (hw.absorb (hp.trace ht) ha)
    | send he ht hr hw => exact .send he ht hr (hw.absorb (hp.trace ht) ha)
  same := e.same

@[macro_inline] def preload {X : Type} {P : X → Prop}
    (t : Unit → Run X) (hval : P (t ()).val) (hw : (t ()).work ≤ d*16384)
    (hz : (t ()).peak=0) (e : ∀ i, P i → FF' p view c a) :
    FF' p view c (a+d+1) where
  run h x :=
    let q := t ()
    let r := (e q.val hval).run h x
    ⟨r.val,q.work+r.work+16,max q.peak r.peak⟩
  ok := by
    intro K _ _ N h x y hx
    have hu : Credit N c d 0 (t ()).work := hw.trans (by
      rw [Nat.mul_zero,Nat.zero_add]
      exact Nat.mul_le_mul_left _ (rate_large _))
    have fixed {u w : ℕ} (hv : Credit N c a w u) :
        Credit N c (a+d+1) w ((t ()).work+u+16) := by
      have ht := hu.join (z:=16) hv (by omega) (by decide)
      rwa [Nat.zero_add,Nat.add_comm d] at ht
    simp only [hz,Nat.zero_max]
    cases (e (t ()).val hval).ok h hx with
    | fail he ht hp => exact .fail he ht (fixed hp)
    | send he ht hr hp => exact .send he ht hr (fixed hp)
  same := by
    intro K _ _ h g x
    have := (e (t ()).val hval).same h g x
    exact ⟨this.1,by simp only [this.2]⟩

end Rank2.OnlineFrame
