import Rank2.UniformForest.Replay

/-! Executable primitives for forest fragments. Only program indices
and proof terms refer to a source expression or to a logical label. -/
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

@[macro_inline] def mono (e : FF' p view c b) (hc : c ≤ c') (hb : b ≤ b') :
    FF' p view c' b' where
  run := e.run
  ok := fun h _ _ hx => (e.ok h hx).mono hc hb
  same := e.same

@[macro_inline] def fail : FF' (Flow.fail (A:=A) (V:=V)) view c 1 where
  run _ _ := .step none 8
  ok := fun h _ y _ => .fail rfl (Trace.fail h y) (Credit.sm _ _ (show 8 ≤ 16384 by decide))
  same := fun _ _ _ => ⟨rfl,rfl⟩

@[macro_inline] def send (z : α) {q : Code A (V (view z))} (e : EC q c b) :
    FF' (Flow.send (V:=V) (view z) q) view c (b+1) where
  run h x :=
    let t := e.run h x
    ⟨some ⟨z,t.val⟩,t.work+16,t.peak⟩
  ok := by
    intro K _ _ N h x y hx
    have he := e.ok h hx
    refine .send (z:=z) rfl ?_ he.rep (he.paid.charge (show 16 ≤ 16384 by decide))
    simp only [he.peak]
    exact Trace.send h y _ _
  same := by
    intro K _ _ h g x
    simp only [Same,(e.same h g x).1,(e.same h g x).2,and_self]

@[macro_inline] def label (z : α) :
    FF' (Flow.label (A:=A) (view z)) view c 2 :=
  send z EC.arg

@[macro_inline] def fixed {q : Code A B} (e : EC q c b) : FF (Flow.fixed q) c (b+1) :=
  send (view:=id) (V:=fun _ : Unit => B) () e

@[macro_inline] def after {f : Flow B V} {q : Code A B}
    (u : EC q c b) (v : FF' f view c b') :
    FF' (Flow.after q f) view c (b+b'+1) where
  run h x := chain (u.run h x) (v.run h)
  ok := by
    intro K _ _ N h x y hx
    have hu := u.ok h hx
    cases v.ok h hu.rep with
    | fail hv hp hw =>
      refine .fail hv ?_ (hu.paid.join hw)
      simp only [chain,hu.peak]
      exact Trace.after q hp
    | send hv hp hr hw =>
      refine .send hv ?_ (hr.mono (by omega)) (hu.paid.join hw)
      simp only [chain,hu.peak]
      exact Trace.after q hp
  same := fun h g x => (u.same h g x).chain (v.same h g)

@[macro_inline] def keep {f : Flow (Both A B) V} {q : Code A B}
    (u : EC q c b) (v : FF' f view c b') :
    FF' (Flow.keep q f) view c (1+b+1+b'+1) := after (EC.pair EC.arg u) v

end FF'
end Rank2.Online
