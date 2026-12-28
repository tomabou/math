import GMP.Time.Search.MiniDrain

/-!
# One output per nonterminal step gives a total cost certificate
-/

namespace GMP.Search.Mini

open GMP.Cost GMP.Queries.Digit

namespace Drain

variable {E S O W : Type}

inductive Trace (step : W → O → W → Prop) (stop : W → Prop) : W → List O → W → Prop
| halt {u} (last : stop u) : Trace step stop u [] u
| next {u v w o l} (head : step u o v) (tail : Trace step stop v l w) : Trace step stop u (o::l) w

inductive One (rep : S → W → Prop) (step : W → O → W → Prop)
    (stop : W → Prop) (left : W → ℕ) (u : W) : Reply S O → Prop
| halt {x o} (same : rep x u) (last : stop u) : One rep step stop left u ((x,o),true)
| next {v x o} (fresh : rep x v) (doit : step u o v) (lt : left v < left u) :
    One rep step stop left u ((x,o),false)

structure Rule (p : Decide E S O) (e : E) (rep : S → W → Prop)
    (step : W → O → W → Prop) (stop : W → Prop) (left : W → ℕ) (rate : ℕ) : Prop where
  move : ∀ {x u}, rep x u → One rep step stop left u (p (e,x)).1
  cost : ∀ {x u}, rep x u → (p (e,x)).2 ≤ rate

variable {p : Decide E S O} {e : E} {rep : S → W → Prop}
    {step : W → O → W → Prop} {stop : W → Prop} {left : W → ℕ} {rate n : ℕ}

theorem Rule.segment (r : Rule p e rep step stop left rate) (i h : ℕ)
    (a : Array O) {x : S} {u : W} (v : rep x u) (bound : left u < n) :
    ∃ y b w l d, Cost.untilFrom (fun _ => body p) n i ((h,e,x),a) = (((h,e,y),b),d) ∧
      rep y w ∧ Trace step stop u l w ∧ b.toList = a.toList ++ l ∧
      d ≤ (rate+10)*(l.length+1) := by
  induction n generalizing i a x u with
  | zero => omega
  | succ n ih =>
    have q := r.move v
    have c := r.cost v
    generalize hx : p (e,x) = z at q c
    rcases z with ⟨m,d⟩
    change One rep step stop left u m at q
    change d ≤ rate at c
    cases q with
    | @halt y o w z =>
      refine ⟨y,a,u,[],d+2+2,?_,w,.halt z,by simp,?_⟩
      · simp only [Cost.untilFrom,body_done p hx,ite_true]
      simp only [List.length_nil,Nat.zero_add,Nat.mul_one]; omega
    | @next z y o fresh doit lt =>
      obtain ⟨s,b,w,l,j,eq,g,t,push,fee⟩ := ih (i+1) (a.push o) fresh (by omega)
      refine ⟨s,b,w,o::l,d+7+3+j,?_,g,.next doit t,?_,?_⟩
      · simp only [Cost.untilFrom,body_out p hx,Bool.false_eq_true,ite_false,eq]
      · simp [push]
      rw [List.length_cons,Nat.mul_succ]
      omega

theorem Rule.spec (r : Rule p e rep step stop left rate) (blank : O)
    {x : S} {u : W} (v : rep x u) (bound : left u < n) :
    ∃ y b w d, run p blank (n,e,x) = (((e,y),b),d) ∧ rep y w ∧
      Trace step stop u b.toList w ∧ d ≤ 3+(rate+10)*(b.size+1) := by
  obtain ⟨y,b,w,l,d,h,g,t,e',c⟩ := r.segment 0 n #[] v bound
  simp only [List.nil_append] at e'
  subst l
  refine ⟨y,b,w,1+(d+0+1)+1,?_,g,t,?_⟩
  · simp only [run,Cost.bind,Cost.extend,Cost.alloc,Array.replicate_zero,drain,
      Cost.repeatUntil,h,ret]
  rw [Array.length_toList] at c
  omega

end Drain

end GMP.Search.Mini

