import GMP.Near.Fixed.Formula

/-!
# Building a table of fixed-width records from scalar expressions
-/

namespace GMP.Near.Fixed

open GMP.Cost GMP.Reduction.ArrayCode

variable {E Y F : Type} [Field F] [DecidableEq F] {n : E → ℕ} {f : E × ℕ → Y}

def collectStep (p : Formula F f) (i : ℕ) (x : E) (a : Array Y) :=
  Cost.bind (p.run (x,i)) fun y => Cost.write a i y

def collect (d : Y) (p : Formula F f) (n : ℕ) (x : E) :=
  Cost.bind (alloc n d) fun a => loop n (fun i => collectStep p i x) a

theorem checkedCollectStep (p : Formula F f) :
    Checked F (fun v : ℕ × E × Array Y =>
      keep v.2.1 (collectStep p v.1 v.2.1 v.2.2)) := by
  have save : Move F (fun q : (ℕ × E × Array Y) × Y => q.1.2) := .comp .fst .snd
  exact .bind (.input (.pair (.fst (.snd .arg)) (.fst .arg)) p.check)
    (.update p.check.scalar save (.fst (.fst .arg)) (.snd .arg))

theorem checkedCollect (d : Y) (p : Formula F f) (h : View F n) :
    Checked F (fun x => keep x (collect d p (n x) x)) := by
  have run := checkedLoop (body := collectStep p) h (checkedCollectStep p)
  exact .pipe (.extend p.check.scalar h (.lit p.check.scalar d)) run

theorem collect_spec (d : Y) (p : Formula F f) (x : E) (n C : ℕ)
    (bound : ∀ i < n, (p.run (x,i)).2 ≤ C) :
    let z := collect d p n x
    z.1.size = n ∧ (∀ i < n, z.1[i]? = some (f (x,i))) ∧ z.2 ≤ 3+n*(C+7) := by
  let P := fun i (a : Array Y) => a.size = n ∧ ∀ j < i, a[j]? = some (f (x,j))
  have init : P 0 (Array.replicate n d) := ⟨Array.size_replicate,by simp⟩
  have step (i) (hi : i < n) a (ha : P i a) :
      P (i+1) (collectStep p i x a).1 ∧ (collectStep p i x a).2 ≤ C+2 := by
    simp only [collectStep,Cost.bind,Cost.write,p.value]
    refine ⟨⟨Array.size_setIfInBounds.trans ha.1,?_⟩,by have := bound i hi; omega⟩
    intro j hj
    have lt := hi.trans_eq ha.1.symm
    by_cases eq : i = j
    · subst j
      simp [lt]
    simpa [eq] using ha.2 j (by omega)
  obtain ⟨ok,cost⟩ := loop_bound P init step
  refine ⟨ok.1,ok.2,?_⟩
  simp only [collect,Cost.bind,alloc]
  simp only [Nat.mul_add] at cost ⊢
  omega

end GMP.Near.Fixed
