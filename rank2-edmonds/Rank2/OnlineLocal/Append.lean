import Rank2.OnlineLocal.Compose

/-! Accounting for a step executed after the recursive call. -/
set_option autoImplicit false
namespace Rank2.Online
open Large
variable {A B C W : Wire} {α β I J : Type} {p : Flow A B α}
  {view : I → α} {out : J → β} {a b c d n : ℕ}

theorem Must.keep (hp : Must p n) : Must p.keep n := by
  intro K _ _ h x D W e k
  simp only [Flow.keep,Code.run,Run.bind,Run.pure,Nat.zero_add]
  exact hp K h x _ _ _ _

theorem Must.pre (hp : Must p n) (f : Code W A) : Must (p.pre f) n := by
  intro K _ _ h x D U e k
  unfold Flow.pre Flow.bind
  rw [Trace.exec f () h x e (fun _ => p.compile k)]
  exact (hp K h _ D U e k).trans (Nat.le_add_left ..)

theorem Must.around (hp : Must p n) (f : Code W A) (g : α → Code (Both W B) C) :
    Must (p.withData f g) n := ((hp.pre f).keep).bind _

theorem Must.leftSide (hp : Must p n) (W : Wire) : Must (p.left W) n := hp.around _ _
theorem Must.rightSide (hp : Must p n) (W : Wire) : Must (p.right W) n := hp.around _ _

namespace EF'

@[macro_inline] def append {f : α → Flow B C β} (e : EF' p view c a)
    (k : ∀ i, EF' (f (view i)) out d b)
    (hw : ∀ i, Pays (f (view i)) 1) (hc : d+b+1 ≤ c := by decide) :
    EF' (p.bind f) out c a where
  run h x := chain (e.run h x) (fun v => (k v.1).run h v.2)
  ok := by
    intro K _ _ N h x y hx
    obtain ⟨s,u,ht,hr,hp⟩ := e.ok h hx
    obtain ⟨t,v,ht',hr',hp'⟩ := (k (e.run h x).val.1).ok h hr
    have hv := hw (e.run h x).val.1 K h s
    rw [ht'.finish] at hv
    have hu := hp.plus (hp'.single hv hc) le_rfl
    simp only [Nat.add_zero,←Nat.add_assoc] at hu
    exact ⟨t,u+v,ht.bind ht',hr'.mono (by omega),hu⟩
  same := fun h g x => (e.same h g x).chain fun v => (k v.1).same h g v.2

end EF'
end Rank2.Online
