import Rank2.Online.Ops

/-! One balanced-tree path per read and per write. The address encoding
is kept with the allocated table so reading needs no new enumeration. -/
set_option autoImplicit false
namespace Rank2.Online
variable {I K : Type} {A B : Wire} {N c a b d : ℕ}

def tick (p : Run I) (w : ℕ := 32) : Run I := ⟨p.val,p.work+w,p.peak⟩

theorem Same.tick {p q : Run I} (h : Same p q) (w : ℕ := 32) : Same (tick p w) (tick q w) :=
  ⟨h.1,congrArg (· + w) h.2⟩

theorem read_tick {x : Store I K} (i : I) (h : x.tree.depth ≤ limit N) :
    (tick (x.read i)).work ≤ rate N := by
  have := (x.read_cost i).1
  unfold rate limit at *
  simp only [tick]
  omega

theorem put_tick {x : Store I K} (i : I) (v : K) (h : x.tree.depth ≤ limit N) :
    (tick (x.put i v)).work ≤ rate N := by
  have := (x.put_cost i v).1
  unfold rate limit at *
  simp only [tick]
  omega

namespace EC

@[macro_inline] def read {p : Code A (Table I B)} {q : Code A (Addr I)}
    (e : EC p c a) (f : EC q c b) (hc : a+b+1 ≤ c := by decide) :
    EC (.read p q) c 0 where
  run h x := (e.run h x).bind fun t => (f.run h x).bind fun i => tick (t.read i)
  ok := by
    intro K _ _ N h x y hx
    rw [Code.run]
    have he := e.ok h hx
    have hf := f.ok h hx
    refine Sim.binary he hf hc ?_ ((e.run h x).val.read_cost _).2 ?_ Nat.zero_lt_one
    · dsimp only [tick,Run.step]
      rw [hf.rep.addr]
      exact (he.rep.mono (by omega)).2 _
    · exact read_tick _ (he.rep.mono (by omega)).1
  same := fun h g x => (e.same h g x).bind fun _ => (f.same h g x).bind fun _ => ⟨rfl,rfl⟩

@[macro_inline] def atIdx [Fintype I] {p : Code A (Table I B)}
    (e : EC p c a) (i : I) (hc : a+1 ≤ c := by decide) :
    EC (.atIdx p i) c 0 := e.read (addr i (by omega)) hc

@[macro_inline] def write [DecidableEq I] {p : Code A (Table I B)} {q : Code A (Addr I)}
    {r : Code A B} (e : EC p c a) (f : EC q c b) (g : EC r c d)
    (hc : a+b+d+1 ≤ c := by decide) : EC (.write p q r) c 0 where
  run h x := (e.run h x).bind fun t => (f.run h x).bind fun i =>
    (g.run h x).bind fun v => tick (t.put i v)
  ok := by
    intro K _ _ N h x y hx
    rw [Code.run]
    have he := e.ok h hx
    have hf := f.ok h hx
    have hg := g.ok h hx
    refine ⟨?_,?_,?_⟩
    · simp only [Run.bind_val,Run.step,tick,Run.bind_work,hf.rep.addr]
      exact (he.rep.mono (by omega)).write _ (hg.rep.mono (by omega))
    · exact congrArg₂ max he.peak (congrArg₂ max hf.peak (congrArg₂ max hg.peak
        ((e.run h x).val.put_cost _ _).2.1))
    · simp only [Run.bind_work,← Nat.add_assoc,Run.step]
      refine (((he.paid.plus hf.paid (by omega)).plus hg.paid (by omega)).tick ?_).cost
        Nat.zero_lt_one hc
      exact put_tick _ _ (he.rep.mono (by omega)).1
  same := fun h g' x => (e.same h g' x).bind fun _ => (f.same h g' x).bind fun _ =>
    (g.same h g' x).bind fun _ => ⟨rfl,rfl⟩

end EC
end Rank2.Online
