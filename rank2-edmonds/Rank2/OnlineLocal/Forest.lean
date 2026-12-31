import Rank2.OnlineLocal.Compose
import Rank2.Process.Chain
import Rank2.UniformForest.Retain

/-! An ordinary labelled computation is a dependent computation
whose output wire is constant. This adapter neither inspects nor
constructs any continuation tree. -/
set_option autoImplicit false
namespace Rank2.Online
open Forest UniformForest OnlineLocal
universe u v
variable {A B C : Wire} {I : Type u} {J : Type v} {V : I → Wire} {W : J → Wire}
  {α β : Type} {view : α → I} {next : β → J} {p q : Flow A V} {a b c d : ℕ}

@[macro_inline] def EF'.forest {A B : Wire} {I α : Type} {view : α → I} {p : Large.Flow A B I}
    (e : EF' p view c b) : FF' (Local.takeFlow p) view c (b+1) where
  run h x :=
    let r := e.run h x
    ⟨some ⟨r.val.1,r.val.2⟩,r.work+16,r.peak⟩
  ok := by
    intro K _ _ N h x y hx
    obtain ⟨z,w,ht,hr,hp⟩ := e.ok h hx
    refine .send (z:=(e.run h x).val.1) rfl ?_ hr (hp.charge (by decide))
    intro D C _ k u
    exact ht u k
  same := by
    intro K _ _ h g x
    simp only [Same,(e.same h g x).1,(e.same h g x).2,and_self]

namespace FF'

@[macro_inline] def pad (e : FF' p view c a) (h : a ≤ b := by decide) :
    FF' p view c b := e.mono le_rfl h

@[macro_inline] def relabel (e : FF' p view c a) (h : p=q) : FF' q view c a where
  run := e.run
  ok := by rw [← h]; exact e.ok
  same := e.same

@[macro_inline] def charge (r : Run β) (hr : Charge r b) (e : FF' p view c a) :
    FF' p view c (a+b+1) where
  run h x := let t := e.run h x; ⟨t.val,t.work+r.work+16,max t.peak r.peak⟩
  ok := by
    intro K _ _ N h x y hx
    cases e.ok h hx with
    | fail hv ht hp => exact .fail hv (by simp only [hr.peak,Nat.max_zero,ht]) (hp.surcharge hr.work)
    | send hv ht hm hp =>
      exact .send hv (by simp only [hr.peak,Nat.max_zero,ht]) hm (hp.surcharge hr.work)
  same := fun h g x => ⟨(e.same h g x).1, by simp only [(e.same h g x).2]⟩

end FF'
end Rank2.Online
