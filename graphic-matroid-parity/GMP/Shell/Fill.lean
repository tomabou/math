import GMP.Reduction.Array.Marks
import GMP.Structures.Auto

/-!
# Constructing scalar arrays from indexed read-only expressions

Unlike a scalar parameter, the unchanged environment may include
read-only tables. All writes go to a single fresh array.
-/

namespace GMP.Shell

open GMP.Cost GMP.Reduction.ArrayCode

variable {A E F : Type} [Field F] [DecidableEq F]

abbrev Generator (A : Type) := ℕ → Run A

def fillCell (g : Generator A) (i : ℕ) (a : Array A) :=
  Cost.bind (g i) (Cost.write a i)

def fill (d : A) (n : ℕ) (g : Generator A) :=
  Cost.bind (alloc n d) fun a => loop n (fillCell g) a

def Reads (F : Type) [Field F] [DecidableEq F] (g : E → Generator A) :=
  Expr F (fun z : E × ℕ => g z.1 z.2)

theorem Reads.focus {X : Type} {q : X → E} {g : E → Generator A}
    (h : Reads F g) (v : View F q) : Reads F (fun x => g (q x)) :=
  Expr.input (.pair (.comp (.fst .arg) v) (.snd .arg)) h

theorem checkedFillCell {g : E → Generator A} (hg : Reads F g) :
    Checked F (fun z : ℕ × E × Array A => keep z.2.1
      (fillCell (g z.2.1) z.1 z.2.2)) := by
  unfold Reads at hg
  unfold fillCell
  apply letKeep
  · exact .input (.pair (.fst (.snd .arg)) (.fst .arg)) hg
  exact .update hg.scalar (.comp .fst .snd) (.fst (.fst .arg)) (.snd .arg)

theorem checkedFill {n : E → ℕ} {d : E → A} {g : E → Generator A}
    (hn : View F n) (hd : View F d) (hg : Reads F g) :
    Checked F (fun z => keep z (fill (d z) (n z) (g z))) := by
  have body := checkedFillCell hg
  unfold Reads at hg
  have work := checkedLoop (body := fun i z => fillCell (g z) i) hn body
  exact Checked.pipe (Checked.extend hg.scalar hn hd) work

theorem fill_spec {n c : ℕ} {g : Generator A} (d : A) (price : ∀ i < n, (g i).2 ≤ c) :
    let z := fill d n g
    z.1.size = n ∧ (∀ i < n, z.1[i]? = some (g i).1) ∧ z.2 ≤ 3+n*(c+7) := by
  let P := fun i (a : Array A) => a.size = n ∧ ∀ j < i, a[j]? = some (g j).1
  have init : P 0 (Array.replicate n d) := ⟨Array.size_replicate,by simp⟩
  have step (i) (hi : i < n) a (ha : P i a) :
      P (i+1) (fillCell g i a).1 ∧ (fillCell g i a).2 ≤ c+2 := by
    simp only [fillCell,Cost.bind,Cost.write]
    refine ⟨⟨Array.size_setIfInBounds.trans ha.1,?_⟩,by have := price i hi; omega⟩
    intro j hj
    rw [Array.getElem?_setIfInBounds]
    by_cases eq : i = j
    · subst j
      simp [ha.1,hi]
    simp only [eq,ite_false]
    exact ha.2 j (by omega)
  obtain ⟨ok,cost⟩ := loop_bound P init step
  refine ⟨ok.1,ok.2,?_⟩
  simp only [fill,Cost.bind,alloc]
  rw [show c+7 = c+2+2+3 by omega,Nat.mul_add n (c+2+2)]
  omega

end GMP.Shell
