import Rank2.Online.Count

/-! Charge code constructing the next control label, such as insertion
into a finite set. Its bound is paid by the preceding traversal. -/
set_option autoImplicit false
namespace Rank2.Online
open Large
variable {I J α β : Type} {A B : Wire} {a c d n : ℕ}
    {p : Flow A B α} {view : I → α} {out : J → β}

@[macro_inline] def EF'.transform {f : α → β} (e : EF' p view c a) (g : I → Run J)
    (hg : ∀ i, out (g i).val = f (view i)) (hw : ∀ i, (g i).work ≤ listCost d n)
    (hz : ∀ i, (g i).peak=0) (hp : AtLeast p.finish n) :
    EF' (p.map f) out (c+d) (a+d+1) where
  run h x :=
    let r := e.run h x
    let t := g r.val.1
    ⟨(t.val,r.val.2),r.work+t.work+16,max r.peak t.peak⟩
  ok := by
    intro K _ _ N h x y hx
    obtain ⟨s,u,ht,hr,hc⟩ := e.ok h hx
    have hn := hp h y
    rw [ht.finish] at hn
    refine ⟨s,u,?_,hr,?_⟩
    · simpa only [Flow.map,Nat.add_zero,Nat.max_zero,hg,hz] using
        (ht.bind (f:=fun i => Flow.ret (f i)) (Trace.ret _ _ _))
    dsimp only
    rw [Nat.add_comm _ (g _).work]
    exact hc.prepare hn (hw _)
  same := by
    intro K _ _ h h' x
    simp only [Same,(e.same h h' x).1,(e.same h h' x).2,and_self]

theorem Toll.map (hp : Toll p n) (f : α → β) : Toll (p.map f) n :=
  hp.bind (fun i => Toll.ret (f i))

end Rank2.Online
