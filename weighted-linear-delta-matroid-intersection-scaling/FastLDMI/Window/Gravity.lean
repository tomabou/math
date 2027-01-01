import FastLDMI.Window.Summary

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan
noncomputable section
variable {I J V K : Type} [Fintype I] [Fintype J] [Fintype V] [DecidableEq V] [Field K]
  {r : I → ℕ} {q : J → ℕ} {a : I} {b : J} {n m : ℕ} {x : V → I → K} {y : V → J → K}
  {p : I → J} {C : J → I → K} {d : V → ℕ} {P H : Finset V}
  {u : Option (V × I)} {v : Option (V × J)} {h : V} {f : V → K}

def subtract (x : V → I → K) (h : V) (f : V → K) (i : V) (a : I) :=
  x i a - f i * x h a

def Priority (d : V → ℕ) (P : Finset V) (h : V) (f : V → K) :=
  ∀ i ∈ P, f i ≠ 0 → h ∈ P ∧ d i ≤ d h

def Probe (r : I → ℕ) (n : ℕ) (x : V → I → K) (h : V) (P : Finset V) :
    Option I → Prop
  | none => h ∈ P → ∀ a, ¬ Touch r n (x h) a
  | some a => h ∈ P ∧ Lead r n (x h) a

def correct (d : V → ℕ) (h : V) (u : Option (V × I)) : Option I → Option (V × I)
  | none => u
  | some b => match u with
    | some (i,a) => if d h < d i then some (i,a) else some (h,b)
    | none => some (h,b)

omit [Fintype I] [Fintype V] [DecidableEq V] in
theorem Lead.replace {v w : I → K} (p : Lead r n v a)
    (eq : ∀ j, Present r n j → v j = w j) : Lead r n w a := by
  refine ⟨⟨p.contact.1,by rw [← eq _ p.contact.1]; exact p.contact.2⟩,
    fun j h => p.early _ ⟨h.1,?_⟩⟩
  rw [eq _ h.1]; exact h.2

omit [Fintype I] [Fintype V] [DecidableEq V] in
theorem Gold.replace {w : V → I → K} (p : Gold r n x P d u)
    (eq : ∀ i ∈ P, ∀ j, Present r n j → x i j = w i j) : Gold r n w P d u := by
  have v (i : V) (h : i ∈ P) (j : I) (z : Touch r n (w i) j) : Touch r n (x i) j :=
    ⟨z.1,by rw [eq _ h _ z.1]; exact z.2⟩
  cases p with
  | miss m => exact .miss fun i h j z => m i h j (v i h j z)
  | hit m g k => exact .hit m (g.replace (eq _ m)) fun i h j z => k i h j (v i h j z)

omit [Fintype I] [Fintype V] [DecidableEq V] in
theorem Gold.correct_ok (k : Priority d P h f)
    (e : Gold r n (subtract x h f) P d u) {o : Option I} (w : Probe r n x h P o) :
    Gold r n x P d (correct d h u o) := by
  cases o with
  | none =>
    apply e.replace
    intro i l j b
    by_cases t : f i = 0
    · simp [subtract,t]
    have z : x h j = 0 := by by_contra s; exact w (k i l t).1 j ⟨b,s⟩
    simp [subtract,z]
  | some b =>
    have t : h ∈ P ∧ Lead r n (x h) b := w
    have z (i : V) (l : i ∈ P) (u : d h < d i) (a : I) :
        subtract x h f i a = x i a := by
      have g : f i = 0 := by by_contra p; exact u.not_ge (k _ l p).2
      simp [subtract,g]
    have q (i : V) (l : i ∈ P) (a : I) (p : Touch r n (x i) a) (u : d h < d i) :
        Touch r n (subtract x h f i) a := ⟨p.1,by rw [z i l u]; exact p.2⟩
    cases e with
    | miss m =>
      exact .hit t.1 t.2 fun i l a p => le_of_not_gt fun g => m i l a (q i l a p g)
    | @hit i a m v u =>
      rw [correct]
      split
      · rename_i b'
        refine .hit m (v.replace (fun j _ => z i m b' j)) ?_
        intro j h k p
        exact le_of_not_gt fun g => g.not_ge (u j h k (q j h k p (b'.trans g)))
      · rename_i b'
        refine .hit t.1 t.2 ?_
        intro j h k p
        exact le_of_not_gt fun g => b' (g.trans_le (u _ h k (q _ h k p g)))

end
end FastLDMI.Gliding
