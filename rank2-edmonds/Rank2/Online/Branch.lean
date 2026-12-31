import Rank2.Online.Access

/-! Conditional execution does not construct either continuation until
the flag is known. -/
set_option autoImplicit false
namespace Rank2.Online
variable {I K : Type} {A B : Wire} {N c a b d w w' x y : ℕ}

theorem Credit.branch (h : Credit N c a w x) (g : Credit N c b w' y)
    (hc : a+b+1 ≤ c) : Credit N c 0 (w+(1+w')) (x+y+16) := by
  rw [show w+(1+w') = w+w'+1 by omega]
  exact (h.join g (by omega) (by decide)).cost Nat.zero_lt_one hc

def branch (t : Run Bool) (u v : Unit → Run I) : Run I :=
  chain t fun f => if f then u () else v ()

theorem Same.branch {s t : Run Bool} {u v u' v' : Unit → Run I}
    (h : Same s t) (h₁ : Same (u ()) (u' ())) (h₂ : Same (v ()) (v' ())) :
    Same (branch s u v) (branch t u' v') :=
  h.chain (fun f => by cases f;exact h₂;exact h₁)

theorem Sim.branch {t r : Run Bool} {u v : Unit → Run (Storage B K)}
    {p q : Run (B K)} (h : Sim (K:=K) N c a Flag t r)
    (h₁ : Sim N c b B (u ()) p) (h₂ : Sim N c d B (v ()) q)
    (hc : a+max b d+1 ≤ c) :
    Sim N c 0 B (branch t u v)
      (r.bind fun z => (Run.step ()).bind fun _ => if z then p else q) := by
  have ht := h.rep.addr
  simp only [Online.branch,Online.chain,ht,Run.bind,Run.step,Nat.zero_max]
  split
  · exact ⟨h₁.rep.mono (by dsimp only;omega),congrArg₂ max h.peak h₁.peak,
      h.paid.branch h₁.paid (by omega)⟩
  · exact ⟨h₂.rep.mono (by dsimp only;omega),congrArg₂ max h.peak h₂.peak,
      h.paid.branch h₂.paid (by omega)⟩

namespace EC

@[macro_inline] def cond {t : Code A Flag} {p q : Code A B}
    (e : EC t c a) (f : Unit → EC p c b) (g : Unit → EC q c d)
    (hc : a+max b d+1 ≤ c := by decide) : EC (.cond t p q) c 0 where
  run h x := branch (e.run h x) (fun _ => (f ()).run h x) (fun _ => (g ()).run h x)
  ok := by
    intro K _ _ N h x y hx
    rw [Code.run]
    exact (e.ok h hx).branch ((f ()).ok h hx) ((g ()).ok h hx) hc
  same := fun h g' x => (e.same h g' x).branch ((f ()).same h g' x) ((g ()).same h g' x)

end EC
end Rank2.Online
