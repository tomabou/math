import Rank2.OnlineLocal.Forest
import Rank2.OnlineLocal.Survey

/-! Transfer an additive allowance to the work already performed
in a known nonempty prefix. The transfer also applies on a failing
continuation. -/
set_option autoImplicit false
namespace Rank2.Online
open Forest UniformForest
universe u
variable {A B : Wire} {I : Type u} {V : I → Wire} {α : Type} {view : α → I}
  {f : Flow B V} {p : Code A B} {c d a b z u v w x N n : ℕ}

theorem Credit.frames (h : Credit N c b w x) (g : Credit (N+w) c (n*d+a) z u)
    (hw : n ≤ w) :
    Credit N (c+d) (b+a+1) (w+z) (x+u+16) := by
  apply (h.join g le_rfl (by decide)).transfer
    (hw.trans (Nat.le_add_right ..)) (Nat.le_add_right ..)
  rw [Nat.add_sub_cancel_left,Nat.mul_comm d n]
  omega

@[macro_inline] def FF'.prefix (r : EC p c b) (s : FF' f view c (n*d+a)) (hp : EC.Pays p n) :
    FF' (Flow.after p f) view (c+d) (b+a+1) where
  run h x := chain (r.run h x) (s.run h)
  ok := by
    intro K _ _ N h x y hx
    have he := r.ok h hx
    cases s.ok h he.rep with
    | fail hv ht hw =>
      refine .fail hv ?_ (he.paid.frames hw (hp K h y))
      simp only [chain,he.peak];exact Trace.after p ht
    | send hv ht hr hw =>
      refine .send hv ?_ (hr.mono (by omega)) (he.paid.frames hw (hp K h y))
      simp only [chain,he.peak];exact Trace.after p ht
  same := fun h g x => (r.same h g x).chain (s.same h g)

end Rank2.Online
