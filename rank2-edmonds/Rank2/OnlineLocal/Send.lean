import Rank2.OnlineLocal.Needs
import Rank2.Process.Raw

/-! Widen the logical label universe without ever converting a
runtime label into an abstract forest or a proof-carrying layout. -/
set_option autoImplicit false
namespace Rank2.Online.EF'
open Forest UniformForest
universe u
variable {A B : Wire} {I : Type u} {α β γ : Type} {view : β → α} {out : γ → I}
  {p : Large.Flow A B α} {c b : ℕ}

@[macro_inline] def relay {f : α → I} (e : EF' p view c b) (g : β → γ)
    (he : ∀ i, out (g i) = f (view i)) : FF' (Local.relay p f) out c (b+1) where
  run h x :=
    let r := e.run h x
    ⟨some ⟨g r.val.1,r.val.2⟩,r.work+16,r.peak⟩
  ok := by
    intro K _ _ N h x y hx
    obtain ⟨z,w,ht,hr,hc⟩ := e.ok h hx
    refine .send (z:=g (e.run h x).val.1) rfl ?_ hr (hc.charge (by decide))
    intro D C _ k u
    simp only [he]
    exact ht u (fun i => k (f i))
  same := by
    intro K _ _ h g x
    simp only [Same,(e.same h g x).1,(e.same h g x).2,and_self]

end Rank2.Online.EF'
