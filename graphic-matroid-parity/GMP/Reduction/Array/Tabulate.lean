import GMP.Reduction.Array.CheckCounts

/-!
# Generating a scalar table from a checked expression

The two loops charge all initialized cells, all subsequent writes, and
every evaluation of the generating expression.
-/

namespace GMP.Reduction.ArrayCode

open GMP.Cost

def tabStep (f : Digit) (i : ℕ) (a : Array ℕ) : Run (Array ℕ) :=
  Cost.bind (f i) fun v => Cost.write a i v

def tabulate (n : ℕ) (f : Digit) :=
  Cost.bind (alloc n 0) fun t => loop n (tabStep f) t

theorem tabulate_spec (n : ℕ) (f : Digit) {c : ℕ} (bound : ∀ i < n, (f i).2 ≤ c) :
    let t := tabulate n f
    t.1.size = n ∧ (∀ i < n, load t.1 i = (f i).1) ∧ t.2 ≤ 3+n*(c+7) := by
  let P := fun i (a : Array ℕ) => a.size = n ∧ ∀ j < i, load a j = (f j).1
  have init : P 0 (Array.replicate n 0) := ⟨Array.size_replicate,by simp⟩
  have step (i) (hi : i < n) a (ha : P i a) :
      P (i+1) (tabStep f i a).1 ∧ (tabStep f i a).2 ≤ c+2 := by
    simp only [tabStep,Cost.bind,Cost.write]
    refine ⟨⟨Array.size_setIfInBounds.trans ha.1,?_⟩,by have := bound i hi; omega⟩
    intro j hj
    rw [load_write _ _ _ _ (by omega)]
    split
    · next eq => rw [eq]
    · exact ha.2 j (by omega)
  obtain ⟨ok,cost⟩ := loop_bound P init step
  refine ⟨ok.1,ok.2,?_⟩
  simp only [tabulate,Cost.bind,alloc]
  rw [show c+7 = c+2+2+3 by omega,Nat.mul_add n (c+2+2)]
  omega

theorem tabulate_list {xs : List ℕ} {n : ℕ} (f : Digit) (hlen : xs.length = n)
    (entry : ∀ i < n, xs[i]? = some (f i).1) {c : ℕ} (bound : ∀ i < n, (f i).2 ≤ c) :
    (tabulate n f).1.toList = xs ∧ (tabulate n f).2 ≤ 3+n*(c+7) := by
  obtain ⟨len,all,cost⟩ := tabulate_spec n f bound
  refine ⟨?_,cost⟩
  apply List.ext_getElem?
  intro i
  by_cases hi : i < n
  · rw [get_load _ i (by omega),all i hi,entry i hi]
  · rw [Array.getElem?_toList,Array.getElem?_eq_none (by omega),
      List.getElem?_eq_none (by omega)]

variable {E F : Type} [Field F] [DecidableEq F] {f : E → Digit} {n : E → ℕ}

theorem checkedTabStep (hf : ReadDigit F f) :
    Checked F (fun z : ℕ × E × Array ℕ => keep z.2.1 (tabStep (f z.2.1) z.1 z.2.2)) := by
  unfold tabStep
  apply letKeep
  · exact .input (.pair (.fst (.snd .arg)) (.fst .arg)) hf
  exact editKeep (.comp .fst .snd) (.fst (.fst .arg)) (.snd .arg)

theorem checkedTabulate (hf : ReadDigit F f) (hn : View F n) :
    Checked F (fun x => keep x (tabulate (n x) (f x))) := by
  have run := checkedLoop (body := fun i e => tabStep (f e) i) hn (checkedTabStep hf)
  exact Checked.pipe (Checked.extend .index hn (.lit .index 0)) run

/-- Equality at every legal index determines an array. -/
theorem ext {a b : Array ℕ} (len : a.size = b.size)
    (h : ∀ i < a.size, load a i = load b i) : a = b := by
  apply Array.ext len
  intro i ha hb
  have hi := h i ha
  rwa [load_eq ha,load_eq hb] at hi

end GMP.Reduction.ArrayCode
