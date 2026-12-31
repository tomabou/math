import Rank2.Forest.Arrives

/-! Exact outcomes of a dependent continuation protocol. Unlike the
specification labels, the observed result need not contain any program.
The same prefix of an execution must work with every continuation. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open Forest Run
universe u v
variable {K : Type} [Field K] [DecidableEq K] {h : K → ℕ} {g : Gauge K}
    {A B C D : Wire} {I : Type u} {J : Type v} {V : I → Wire} {W : J → Wire}
    {i : I} {a : A K} {y : V i K}
    {w w' t t' b b' c c' N : ℕ} {p : Flow A V} {q : ∀ i, Flow (V i) W}


inductive Outcome {I : Type u} (V : I → Wire) (K : Type) where
  | fail
  | send (i : I) (y : V i K)

def Outcome.follow (r : Outcome V K) (h : K → ℕ)
    (no : Code D B) (k : ∀ i, Code (Both D (V i)) B) (x : D K) : Run (B K) :=
  match r with
  | .fail => no.run h x
  | .send i y => (k i).run h (x,y)

def prefixCost (w b : ℕ) {α : Type} (v : Run α) : Run α :=
  ⟨v.val,w+v.work,max b v.peak⟩

theorem stacked {α : Type} (z : Run α) :
    prefixCost w b (prefixCost w' b' z) = prefixCost (w+w') (max b b') z := by
  simp only [prefixCost,add_assoc,max_assoc]

def Trace (h : K → ℕ) (p : Flow A V) (a : A K) (w b : ℕ) (r : Outcome V K) :=
  ∀ (D B : Wire) (no : Code D B) (k : ∀ i, Code (Both D (V i)) B) (x : D K),
    (p D B no k).run h (x,a) = prefixCost w b (r.follow h no k x)

namespace Trace

theorem fail (h : K → ℕ) (a : A K) :
    Trace h (Flow.fail : Flow A V) a 0 0 .fail := by
  intro D B no k x
  simp only [Flow.fail,Code.run,Run.bind,Run.pure,prefixCost,Outcome.follow,
    zero_add,Nat.zero_max]

theorem send (h : K → ℕ) (a : A K) (i : I) (e : Code A (V i)) :
    Trace h (Flow.send i e : Flow A V) a (e.run h a).work (e.run h a).peak
      (.send i (e.run h a).val) := by
  intro D B no k x
  simp only [Flow.send,Code.run,Run.bind,Run.pure,prefixCost,Outcome.follow,
    zero_add,add_zero,Nat.zero_max,Nat.max_zero]

theorem failure (hp : Trace h p a w b .fail) (q : ∀ i, Flow (V i) W) :
    Trace h (p.bind q) a w b .fail := by
  intro D B no k x
  exact hp D B no (fun i => q i D B no k) x

theorem bind {r : Outcome W K} (hp : Trace h p a w b (.send i y))
    (hq : Trace h (q i) y w' b' r) :
    Trace h (p.bind q) a (w+w') (max b b') r := by
  intro D B no k x
  rw [Flow.bind,hp]
  change prefixCost w b ((q i D B no k).run h (x,y)) = _
  rw [hq,stacked]

theorem after (e : Code A C) {f : Flow C V} {r : Outcome V K}
    (hf : Trace h f (e.run h a).val w b r) :
    Trace h (Flow.after e f) a ((e.run h a).work+w) (max (e.run h a).peak b) r := by
  intro D B no k x
  simp only [Flow.after,Code.run,Run.bind,Run.pure,zero_add,add_zero,
    Nat.zero_max,Nat.max_zero,hf D B no k x,prefixCost,add_assoc,max_assoc]

theorem branch (e : Code A Flag) {f f' : Flow A V} {r : Outcome V K}
    (hf : Trace h (if (e.run h a).val then f else f') a w b r) :
    Trace h (Flow.branch e f f') a ((e.run h a).work+1+w) (max (e.run h a).peak b) r := by
  intro D B no k x
  cases he : (e.run h a).val <;>
    simp only [he,Bool.false_eq_true,↓reduceIte] at hf <;>
    simp only [Flow.branch,Code.run,Run.bind,Run.pure,Run.step,zero_add,Nat.zero_max,
      he,Bool.false_eq_true,↓reduceIte,hf D B no k x,prefixCost,add_assoc,max_assoc]

end Trace
end Rank2.UniformForest
