import Rank2.UniformForest.Sequence

/-! A dependent labelled fragment can be fed back to an ordinary
executable block. Only the reported label selects the next generator. -/
set_option autoImplicit false
namespace Rank2.Online
open Forest UniformForest
universe u v
variable {K : Type} [Field K] [DecidableEq K] {h : K → ℕ} {g : Gauge K}
    {A B C D : Wire} {I : Type u} {J : Type v} {V : I → Wire} {W : J → Wire}
    {α β : Type} {view : α → I} {next : β → J}
    {i : I} {a : A K} {x : Storage A K}
    {w w' t t' b b' c c' N : ℕ} {p : Flow A V} {q : ∀ i, Flow (V i) W}


namespace FF'

@[macro_inline] def compile {no : Code D B} {k : ∀ i, Code (Both D (V i)) B}
    (e : FF' p view c b) (f : Unit → EC no c t)
    (u : ∀ z, EC (k (view z)) c t') :
    EC (p D B no k) c (b+max t t'+1) where
  run h x := chain (e.run h x.2) fun
    | none => (f ()).run h x.1
    | some ⟨z,v⟩ => (u z).run h (x.1,v)
  ok := by
    intro K _ _ N h x y hx
    cases e.ok h hx.2 with
    | @fail w hv hp hw =>
      have ht := (f ()).ok h (hx.1.mono (Nat.le_add_right N w))
      rw [show y = (y.1,y.2) from rfl,hp]
      simp only [chain,hv,prefixCost,Outcome.follow]
      exact ⟨ht.rep.mono (by simp only [Nat.add_assoc];exact le_rfl),
        congrArg (max _) ht.peak,hw.join (ht.paid.mono le_rfl (le_max_left ..))⟩
    | @send w z v a hv hp hr hw =>
      have ht := (u z).ok h ((hx.1.mono (Nat.le_add_right N w)).pair hr)
      rw [show y = (y.1,y.2) from rfl,hp]
      simp only [chain,hv,prefixCost,Outcome.follow]
      exact ⟨ht.rep.mono (by simp only [Nat.add_assoc];exact le_rfl),
        congrArg (max _) ht.peak,hw.join (ht.paid.mono le_rfl (le_max_right ..))⟩
  same := by
    intro K _ _ h g x
    apply (e.same h g x.2).chain
    rintro (_|⟨z,v⟩)
    · exact (f ()).same h g x.1
    exact (u z).same h g (x.1,v)

end FF'
end Rank2.Online
