import GMP.Near.Fixed.Runs

/-!
# Cost and ownership of every filled position

The large term telescopes in the prefix length, including when
several successive runs have length zero.
-/

namespace GMP.Near.Fixed

open GMP.Cost GMP.Reduction.ArrayCode

structure Repeated (n : ℕ) (f : ℕ → ℕ) (a : Array ℕ) : Prop where
  size : a.size = f n
  owner : ∀ i < f n, load a i < n ∧ f (load a i) ≤ i ∧ i < f (load a i+1)

variable {i j n : ℕ} {f : ℕ → ℕ} {a : Array ℕ}

theorem Repeated.in_run (h : Repeated n f a) (mono : ∀ i j, i ≤ j → j ≤ n → f i ≤ f j)
    (hi : i < n) (lo : f i ≤ j) (lt : j < f (i+1)) : load a j = i := by
  obtain ⟨hu,left,right⟩ := h.owner j (lt.trans_le (mono _ _ hi le_rfl))
  have l : i ≤ load a j := le_of_not_gt (fun small =>
    right.not_ge ((mono _ _ small hi.le).trans lo))
  have r : load a j ≤ i := le_of_not_gt (fun big =>
    lt.not_ge ((mono _ _ big hu.le).trans left))
  exact r.antisymm l

theorem Repeated.extend (h : Repeated n f a) (le : f n ≤ f (n+1)) :
    let z := repeatNumber n (f (n+1)-f n) a
    Repeated (n+1) f z.1 ∧ z.2 ≤ 1+6*(f (n+1)-f n) := by
  obtain ⟨len,cost,get⟩ := repeat_spec n (f (n+1)-f n) a
  have sz := h.size
  refine ⟨⟨by omega,?_⟩,cost⟩
  intro i hi
  rw [get _ (by omega)]
  split
  next old =>
    obtain ⟨lt,low,high⟩ := h.owner i (old.trans_eq sz)
    exact ⟨lt.trans (Nat.lt_succ_self _),low,high⟩
  exact ⟨Nat.lt_succ_self _,by omega,hi⟩

variable {F E : Type} [Field F] [DecidableEq F] {width : E × ℕ → ℕ} {count : E → ℕ}
    {x : E}

theorem run_loop (p : Formula F width) {C : ℕ}
    (start : f 0 = 0) (mono : ∀ i < n, f i ≤ f (i+1))
    (ok : ∀ i < n, width (x,i) = f (i+1)-f i) (price : ∀ z, (p.run z).2 ≤ C) :
    let z := loop n (fun i => runStep p i x) #[]
    Repeated n f z.1 ∧ z.2 ≤ 1+(C+4)*n+6*f n := by
  induction n with
  | zero =>
    simp only [loop,loopFrom]
    refine ⟨⟨start.symm,?_⟩,by omega⟩
    intro i hi
    omega
  | succ n ih =>
    obtain ⟨prior,cost⟩ := ih (fun i hi => mono i (Nat.lt_succ_of_lt hi))
      (fun i hi => ok i (Nat.lt_succ_of_lt hi))
    have le := mono n (Nat.lt_succ_self _)
    obtain ⟨next,pay⟩ := prior.extend le
    have := price (x,n)
    rw [loop_succ]
    have eq (a) : runStep p n x a =
        (repeatNumber n (f (n+1)-f n) a |>.1,
          (p.run (x,n)).2+(repeatNumber n (f (n+1)-f n) a).2+1) := by
      simp only [runStep,Cost.bind,p.value,ok n (Nat.lt_succ_self _)]
    simp only [eq,Nat.mul_succ]
    exact ⟨next,by omega⟩

theorem runs_spec (len : Formula F count) (p : Formula F width) :
    ∃ C, ∀ x (f : ℕ → ℕ), f 0 = 0 →
      (∀ i < count x, f i ≤ f (i+1)) →
      (∀ i < count x, width (x,i) = f (i+1)-f i) →
      let z := runs len p x
      Repeated (count x) f z.1 ∧ z.2 ≤ C*(count x+1)+6*f (count x) := by
  obtain ⟨A,al⟩ := len.bounded
  obtain ⟨B,bp⟩ := p.bounded
  refine ⟨A+B+6,?_⟩
  intro x f zero mono ok
  obtain ⟨r,cost⟩ := run_loop p zero mono ok bp
  have := al x
  simp only [runs,Cost.bind,len.value,newArray]
  refine ⟨r,?_⟩
  have le := Nat.mul_le_mul_right (count x) (show B+4 ≤ A+B+6 by omega)
  rw [Nat.mul_succ]
  omega

end GMP.Near.Fixed
