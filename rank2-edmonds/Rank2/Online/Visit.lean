import Rank2.Online.Fetch
import Rank2.Online.Range

/-! The visit overhead of a loop can always be charged to a nonempty
iteration, even when only the first instruction is known. The body
supplies its measured work and the loop incurs a constant tick. -/
set_option autoImplicit false
namespace Rank2.Online
open Large
variable {A B C : Wire} {I J α β : Type} {a b c d N n r s u v : ℕ}

theorem Credit.visit (h : Credit N c a r u) (g : Credit (N+r) d b s v)
    (hr : 1 ≤ r) (hc : c+a+1 ≤ d) :
    Credit N d b (r+s) (u+v+16) := by
  have hh : Credit N d 0 r (u+16) := by
    apply (h.charge (z:=16) (by decide)).extend _ le_rfl
    have hs := Nat.mul_le_mul_right r hc
    have ha := Nat.le_mul_of_pos_right a hr
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul] at hs
    omega
  rw [Nat.add_right_comm,← Nat.zero_add b]
  exact hh.plus g

@[macro_inline] def EC.visit {p : Code A B} {q : Code B C}
    (e : EC p c a) (t : Unit → EC q d b) (hp : AtLeast p 1)
    (hc : c+a+1 ≤ d := by decide) : EC (p.seq q) d b where
  run h x := chain (e.run h x) ((t ()).run h)
  ok := by
    intro K _ _ N h x y hx
    have ht := e.ok h hx
    have hu := (t ()).ok h ht.rep
    refine ⟨hu.rep.mono ?_,congrArg₂ max ht.peak hu.peak,ht.paid.visit hu.paid (hp h y) hc⟩
    simp only [Code.run,Run.bind_work,Nat.add_assoc,le_refl]
  same := fun h g x => (e.same h g x).chain ((t ()).same h g)

namespace EF'
variable {p : Flow A B α} {f : α → Flow B C β} {view : I → α} {out : J → β}

@[macro_inline] def visit (e : EF' p view c a) (k : ∀ i, EF' (f (view i)) out d b)
    (hp : AtLeast p.finish 1) (hc : c+a+1 ≤ d := by decide) :
    EF' (p.bind f) out d b where
  run h x := chain (e.run h x) (fun v => (k v.1).run h v.2)
  ok := by
    intro K _ _ N h x y hx
    obtain ⟨s,u,ht,hr,hv⟩ := e.ok h hx
    obtain ⟨t,v,ht',hr',hv'⟩ := (k (e.run h x).val.1).ok h hr
    have hn := hp h y
    rw [ht.finish] at hn
    exact ⟨t,u+v,ht.bind ht',hr'.mono (by omega),hv.visit hv' hn hc⟩
  same := fun h g x => (e.same h g x).chain fun v => (k v.1).same h g v.2

@[macro_inline] def prepareRun {i : J} (t : Unit → Run J)
    (he : (t ()).val = i) (hw : (t ()).work ≤ listCost d n) (hz : (t ()).peak=0)
    (e : ∀ j, j=i → EF' p view c a) (hp : AtLeast p.finish n) :
    EF' p view (c+d) (a+d+1) where
  run h x :=
    let u := t ()
    let v := (e u.val he).run h x
    ⟨v.val,u.work+v.work+16,max u.peak v.peak⟩
  ok := by
    intro K _ _ N h x y hx
    obtain ⟨z,w,ht,hr,hv⟩ := (e _ he).ok h hx
    have hn := hp h y
    rw [ht.finish] at hn
    simp only [hz,Nat.zero_max]
    exact ⟨z,w,ht,hr,hv.prepare hn hw⟩
  same := by
    intro K _ _ h g x
    have ht := (e _ he).same h g x
    exact ⟨ht.1,congrArg (fun v => (t ()).work+v+16) ht.2⟩

end EF'
end Rank2.Online
