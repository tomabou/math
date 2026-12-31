import Rank2.UniformForest.Trace
import Rank2.Forest.Collected

/-! Exact accounting for independent label reads. When each component
returns successfully, both the outcome and the cost are invariant under
permutation, including the peak and all continuations. No executable
use of the noncomputable enumeration in Flow.collect is necessary. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open Forest Run
variable {K : Type} [Field K] [DecidableEq K] {h : K → ℕ}
    {A B C D : Wire} {I J : Type} {V : I → Type}
    {i : I} {j : J} {x : A K} {f : ∀ i, Select A (V i)} {u : ∀ i, V i}
    {w b : I → ℕ}

namespace Trace

theorem label (h : K → ℕ) (x : A K) (i : I) :
    Trace h (Flow.label i) x 0 0 (.send i x) :=
  Trace.send (V:=fun _ : I => A) h x i .arg

theorem gather [DecidableEq I] (l : List I) (hn : l.Nodup)
    (hf : ∀ i, Trace h (f i) x (w i) (b i) (.send (u i) x)) :
    ∃ r, (∀ i ∈ l, r i = some (u i)) ∧
      Trace h (Flow.gather f l) x (∑ i ∈ l.toFinset, w i) (l.toFinset.sup b) (.send r x) := by
  induction l with
  | nil =>
    refine ⟨fun _ => none,by simp,?_⟩
    simpa [Flow.gather] using label h x (fun i => (none : Option (V i)))
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hn
    obtain ⟨r,hr,hp⟩ := ih hl
    let s := Function.update r i (some (u i))
    refine ⟨s,?_,?_⟩
    · intro j hj
      by_cases hji : j = i
      · subst j; simp [s]
      rw [show s j = _ from Function.update_of_ne hji _ _]
      exact hr j ((List.mem_cons.mp hj).resolve_left hji)
    rw [Flow.gather,List.toFinset_cons,Finset.sum_insert (by simpa using hi),Finset.sup_insert]
    refine (hf i).bind ?_
    have he := hp.bind (q:=fun t => Flow.label (Function.update t i (some (u i))))
      (label h x s)
    simpa using he

theorem collect [Fintype I]
    (hf : ∀ i, Trace h (f i) x (w i) (b i) (.send (u i) x)) :
    Trace h (Flow.collect f) x (∑ i, w i) (Finset.univ.sup b) (.send u x) := by
  classical
  obtain ⟨r,hr,hp⟩ := gather (Finset.univ : Finset I).toList (Finset.nodup_toList _) hf
  simp only [Finset.toList_toFinset] at hp
  have he : r = fun i => some (u i) := funext fun i => hr i (by simp)
  subst r
  unfold Flow.collect
  rw [← Nat.add_zero (∑ i, w i),← Nat.max_zero (Finset.univ.sup b)]
  exact hp.bind (by rw [dite_eq_left (by simp)];exact label h x u)

end Trace
end Rank2.UniformForest
