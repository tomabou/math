import GMP.Near.Fixed.Tables

/-!
# A scalar recurrence stored in a fresh array

Iteration i is allowed to consult entries computed at earlier
iterations. Its result is written to the i-th position exactly once.
-/

namespace GMP.Near.Fixed

open GMP.Cost GMP.Reduction.ArrayCode

variable {F X : Type} [Field F] [DecidableEq F] {sizeOf : X → ℕ}
  {value : X × ℕ × Array ℕ → ℕ}

def seriesCell (p : Formula F value) (x : X) (i : ℕ) (a : Array ℕ) :=
  Cost.bind (p.run (x,i,a)) (Cost.write a i)

def series (n : Formula F sizeOf) (p : Formula F value) (x : X) :=
  Cost.bind (n.run x) fun len =>
  Cost.bind (alloc len 0) fun a => loop len (seriesCell p x) a

theorem checkedSeriesCell (p : Formula F value) :
    Checked F (fun z : ℕ × (X × ℕ) × Array ℕ => keep z.2.1
      (seriesCell p z.2.1.1 z.1 z.2.2)) := by
  unfold seriesCell
  apply letKeep
  · exact .input (.pair (.fst (.fst (.snd .arg))) (.pair (.fst .arg) (.snd (.snd .arg)))) p.check
  exact .update .index (.comp .fst .snd) (.fst (.fst .arg)) (.snd .arg)

theorem checkedSeries (n : Formula F sizeOf) (p : Formula F value) :
    Checked F (fun x => keep x (series n p x)) := by
  have work := checkedLoop (body := fun i (z : X × ℕ) => seriesCell p z.1 i)
    (.snd .arg) (checkedSeriesCell p)
  have rt := Checked.pipe (Checked.extend .index (.snd .arg) (.lit .index 0)) work
  exact letKeep n.check (.output rt (.split .fst .arg))

theorem series_spec (n : Formula F sizeOf) (p : Formula F value) :
    ∃ C : ℕ, ∀ x (P : ℕ → ℕ → Prop),
      (∀ i < sizeOf x, ∀ a : Array ℕ, (∀ j < i, P j (load a j)) → P i (value (x,i,a))) →
      let y := series n p x
      (∀ i < sizeOf x, P i (load y.1 i)) ∧ y.2 ≤ C*(sizeOf x+1) := by
  obtain ⟨A,run⟩ := n.bounded
  obtain ⟨B,price⟩ := p.bounded
  refine ⟨A+B+11,?_⟩
  intro x P step
  let Q := fun i (a : Array ℕ) => a.size = sizeOf x ∧ ∀ j < i, P j (load a j)
  have init : Q 0 (Array.replicate (sizeOf x) 0) := ⟨Array.size_replicate,by simp⟩
  have body (i) (hi : i < sizeOf x) a (ha : Q i a) :
      Q (i+1) (seriesCell p x i a).1 ∧ (seriesCell p x i a).2 ≤ B+2 := by
    simp only [seriesCell,Cost.bind,Cost.write,p.value]
    refine ⟨⟨Array.size_setIfInBounds.trans ha.1,?_⟩,by have := price (x,i,a); omega⟩
    intro j hj
    rw [load,Array.getElem?_setIfInBounds]
    by_cases eq : i = j
    · subst j
      simpa [ha.1,hi] using step _ hi a ha.2
    simp only [eq,ite_false]
    exact ha.2 j (by omega)
  obtain ⟨ok,cost⟩ := loop_bound Q init body
  simp only [series,Cost.bind,alloc,n.value]
  refine ⟨ok.2,?_⟩
  have h := run x
  have b : sizeOf x*(B+2+2+3) ≤ (A+B+11)*sizeOf x :=
    (Nat.mul_le_mul_left (sizeOf x) (by omega : B+2+2+3 ≤ A+B+11)).trans_eq (Nat.mul_comm ..)
  rw [Nat.mul_add (sizeOf x) (B+2+2)] at b
  rw [Nat.mul_succ]
  omega

end GMP.Near.Fixed
