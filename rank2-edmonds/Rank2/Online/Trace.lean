import Rank2.Large.Interface
import Rank2.Online.Branch

/-! A precise cut at the continuation boundary. It records the logical
label and state as well as the source work and peak up to that cut. -/
set_option autoImplicit false
namespace Rank2.Online
open Large
variable {A B C : Wire} {I K α β : Type} [Field K] [DecidableEq K]

def attach (w t : ℕ) (p : Run I) : Run I := ⟨p.val,w+p.work,max t p.peak⟩

def Trace (p : Flow A B α) (h : K → ℕ) (x : A K) (y : B K) (a : α) (w b : ℕ) :=
  ∀ ⦃D W : Wire⦄ (e : W K) (k : α → Code (Both W B) D),
    (p.compile k).run h (e,x) = attach w b ((k a).run h (e,y))

namespace Trace
variable {h : K → ℕ} {x : A K} {y : B K} {z : C K} {a a' : α} {v : β}
  {w t w' t' : ℕ} {p q : Flow A B α}

theorem ret (x : A K) (a : α) (h : K → ℕ) : Trace (Flow.ret a) h x x a 0 0 := by
  intro D W e k
  simp only [Flow.ret,attach,Nat.zero_add,Nat.zero_max]

theorem exec (r : Code A B) (a : α) (h : K → ℕ) (x : A K) :
    Trace (Flow.exec r a) h x (r.run h x).val a (r.run h x).work (r.run h x).peak := by
  intro D W e k
  simp only [Flow.exec,Code.run,Run.bind,Run.pure,attach,Nat.zero_add,Nat.zero_max,
    Nat.add_zero,Nat.max_zero]

theorem note (r : Code A B) (a : α) (h : K → ℕ) (x : A K) :
    Trace (Flow.note r a) h x x a (r.run h x).work (r.run h x).peak := by
  intro D W e k
  simp only [Flow.note,Code.run,Run.bind,Run.pure,attach,Nat.zero_add,Nat.zero_max]

theorem bind {f : α → Flow B C β}
    (hp : Trace p h x y a w t) (hf : Trace (f a) h y z v w' t') :
    Trace (p.bind f) h x z v (w+w') (max t t') := by
  intro D W e k
  unfold Flow.bind
  rw [hp e (fun i => (f i).compile k),hf e k]
  simp only [attach,Nat.add_assoc,max_assoc]

theorem test {r : Code A Flag}
    (hf : Trace (if (r.run h x).val then p else q) h x y a w t) :
    Trace (Flow.test r p q) h x y a ((r.run h x).work+(1+w)) (max (r.run h x).peak t) := by
  intro D W e k
  simp only [Flow.test,Code.run,Run.bind,Run.pure,Run.step,Nat.zero_add,Nat.zero_max]
  split at hf <;> simp_all only [Bool.false_eq_true,↓reduceIte,hf e k,attach,Nat.add_assoc,max_assoc]

theorem keep (hp : Trace p h x y a w t) : Trace p.keep h x (x,y) a w t := by
  intro D W e k
  have hh := hp (W:=Both W A) (e,x) (fun i =>
    .seq (.pair (.seq .fst .fst) (.pair (.seq .fst .snd) .snd)) (k i))
  simpa only [Flow.keep,Code.run,Run.bind,Run.pure,Nat.zero_add,Nat.zero_max,
    Nat.add_zero,Nat.max_zero] using hh

theorem finish (hp : Trace p h x y a w t) :
    (p.finish.run h x) = ⟨y,w,t⟩ := by
  have hh := hp (W:=A) x (fun _ => (Code.snd : Code (Both A B) B))
  simpa only [Flow.finish,Code.run,Run.bind,Run.pure,attach,Nat.zero_add,Nat.zero_max,
    Nat.add_zero,Nat.max_zero] using hh

theorem route (hp : Trace p h x y a w t) (f : α → Code B C) :
    ((p.route f).run h x) = attach w t ((f a).run h y) := by
  have hh := hp (W:=A) x (fun i => .seq .snd (f i))
  simpa only [Flow.route,Code.run,Run.bind,Run.pure,Nat.zero_add,Nat.zero_max] using hh

theorem identify {y' : B K} (hp : Trace p h x y a w t)
    (hs : Flow.Holds p h x y' a' w' t') : a=a' ∧ y=y' ∧ w ≤ w' ∧ t ≤ t' := by
  classical
  have hid := hs (W:=A) x (fun i => Code.flag (decide (i=a'))) (u := true)
    (w' := 1) (b' := 0) (by simp [Run.Meets,Code.run,Run.step])
  rw [hp] at hid
  have ht := hs.finish
  rw [hp.finish] at ht
  exact ⟨of_decide_eq_true hid.1,ht⟩

end Trace
end Rank2.Online
