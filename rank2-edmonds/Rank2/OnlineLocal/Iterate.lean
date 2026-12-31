import Rank2.OnlineLocal.Relay

/-! A loop charges its frame and the iteration boundary to a
guaranteed operation of the source program. Thus a long iteration does
not accumulate additive simulation overhead. -/
set_option autoImplicit false
namespace Rank2.Online
open Large
variable {A B C : Wire} {α β I J : Type} {a b c d u w x : ℕ}

theorem Credit.single {N : ℕ} (h : Credit N c a w x) (hw : 1 ≤ w) (hc : c+a+1 ≤ d) :
    Credit N d 0 w (x+16) :=
  (h.charge (show 16 ≤ 16384 by decide)).transfer hw (by omega) (by omega)

namespace EC
variable {p : Code A B}

theorem Pays.cond (t : Code A Flag) (p q : Code A B) : Pays (.cond t p q) 1 := by
  intro K _ _ h x
  simp only [Code.run,Run.bind,Run.step]
  omega

theorem Pays.left (hp : Pays p u) (q : Code A C) : Pays (.pair p q) u := by
  intro K _ _ h x
  have := hp K h x
  rw [Code.run,Run.bind_work]
  exact this.trans (Nat.le_add_right ..)

theorem Pays.le (p q : Code A Index) : Pays (.le p q) 1 := by
  intro K _ _ h x
  simp only [Code.run,Run.bind,Run.step]
  omega

theorem Pays.write [DecidableEq I] (t : Code A (Table I B)) (i : Code A (Addr I))
    (v : Code A B) : Pays (.write t i v) 1 := by
  intro K _ _ h x
  simp only [Code.run,Run.bind,Run.step]
  omega

/-- An iteration receives the original input and the running state. -/
@[macro_inline] def next {q : Code (Both A B) B} (e : EC p c a) (f : EC q d b)
    (hw : Pays q 1) (hc : d+b+1 ≤ c := by decide) : EC (.keep p q) c a where
  run h x := chain (e.run h x) (fun v => f.run h (x,v))
  ok := by
    intro K _ _ N h x y hx
    have he := e.ok h hx
    have hf := f.ok h ((hx.mono (Nat.le_add_right ..)).pair he.rep)
    have ht := he.paid.plus (hf.paid.single (hw K h _) hc) le_rfl
    simp only [Nat.add_zero,←Nat.add_assoc] at ht
    rw [Code.run]
    refine ⟨?_,congrArg₂ max he.peak hf.peak,ht⟩
    simpa only [Run.bind,chain,Nat.add_assoc] using hf.rep
  same := fun h g x => (e.same h g x).chain fun v => f.same _ _ _

end EC

namespace EF'
variable {p : Flow A B α} {view : I → α} {out : J → β}

theorem Pays.test (t : Code A Flag) (p q : Flow A B α) : Pays (Flow.test t p q) 1 := by
  intro K _ _ h x
  simp only [Flow.finish,Flow.test,Code.run,Run.bind,Run.step]
  omega

theorem Pays.exec {q : Code A B} (h : EC.Pays q u) (i : α) : Pays (Flow.exec q i) u := by
  intro K _ _ g x
  have := h K g x
  simp only [Flow.finish,Flow.exec,Code.run,Run.bind,Run.pure]
  omega

@[macro_inline] def next {f : α → Flow B C β} (e : EF' p view d a)
    (k : ∀ i, EF' (f (view i)) out c b)
    (hw : Pays p 1) (hc : d+a+1 ≤ c := by decide) : EF' (p.bind f) out c b where
  run h x := chain (e.run h x) (fun v => (k v.1).run h v.2)
  ok := by
    intro K _ _ N h x y hx
    obtain ⟨s,u,ht,hr,hp⟩ := e.ok h hx
    obtain ⟨t,v,ht',hr',hp'⟩ := (k (e.run h x).val.1).ok h hr
    have hu := hw K h y
    rw [ht.finish] at hu
    have he := (hp.single hu hc).plus hp' le_rfl
    rw [Nat.zero_add,Nat.add_right_comm _ 16] at he
    exact ⟨t,u+v,ht.bind ht',hr'.mono (by omega),he⟩
  same := fun h g x => (e.same h g x).chain fun v => (k v.1).same h g v.2

end EF'
end Rank2.Online
