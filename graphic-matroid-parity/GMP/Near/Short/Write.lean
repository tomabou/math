import GMP.Near.Fixed.Many
import GMP.Queries.Digit.Walk

/-!
# A counted map for fixed-width records

The initial contents of the output array and every write to it
are charged. Each loop preserves its read-only context.
-/

namespace GMP.Near.Short

open GMP.Cost GMP.Near.Fixed GMP.Reduction.ArrayCode GMP.Queries.Digit

variable {X Y : Type} {f : X × ℕ → Run Y} {n : X → ℕ}

def stage (f : X × ℕ → Run Y) (i : ℕ) (x : X) (a : Array Y) :=
  Cost.bind (f (x,i)) (Cost.write a i)

def cells (d : Y) (f : X × ℕ → Run Y) (x : X) (m : ℕ) :=
  Cost.bind (alloc m d) fun a => loop m (fun i => stage f i x) a

def produce (d : Y) (len : Formula Bit n) (f : X × ℕ → Run Y) (x : X) :=
  Cost.bind (len.run x) (cells d f x)

theorem checkedStage (s : Scalar Bit Y) (h : Checked Bit (fun z => keep z (f z))) :
    Checked Bit (fun z : ℕ × X × Array Y => keep z.2.1 (stage f z.1 z.2.1 z.2.2)) := by
  have start : Move Bit (fun z : ℕ × X × Array Y => (z.2.2,z.2.1,z.1)) :=
    .comp .unassoc (.comp .swap (.split .arg .swap))
  have save : Move Bit (fun z : Array Y × (X × ℕ) × Y => (z.2.1.1,z.1)) :=
    .comp .swap (.split (.comp .fst .fst) .arg)
  exact .pipe (.input start (.frame h))
    (.update s save (.snd (.fst (.snd .arg))) (.snd (.snd .arg)))

theorem checkedProduce (s : Scalar Bit Y) (d : Y) (len : Formula Bit n)
    (h : Checked Bit (fun z => keep z (f z))) :
    Checked Bit (fun x => keep x (produce d len f x)) := by
  have pre : Move Bit (fun z : ℕ × (X × ℕ) × Array Y => (z.2.1.2,z.1,z.2.1.1,z.2.2)) := by
    certify_cost
  have post : Move Bit (fun z : ℕ × X × Array Y => ((z.2.1,z.1),z.2.2)) := by certify_cost
  have step := Checked.output (.input pre (.frame (checkedStage s h))) post
  have work := checkedLoop (n := fun z : X × ℕ => z.2) (body := fun i x => stage f i x.1)
    (.snd .arg) step
  have go := Checked.pipe (.extend s (.snd .arg) (.lit s d)) work
  unfold produce cells
  exact letKeep len.check (.output go (.split .fst .arg))

structure Written (a : Array Y) (m : ℕ) (P : ℕ → Y → Prop) : Prop where
  size : a.size = m
  cell : ∀ i < m, ∃ y, a[i]? = some y ∧ P i y

theorem cells_spec (d : Y) {m c : ℕ} {x : X} (P : ℕ → Y → Prop)
    (price : ∀ i < m, P i (f (x,i)).1 ∧ (f (x,i)).2 ≤ c) :
    let z := cells d f x m
    Written z.1 m P ∧ z.2 ≤ 3+m*(c+7) := by
  let H := fun i (a : Array Y) => a.size = m ∧ ∀ j < i, ∃ y, a[j]? = some y ∧ P j y
  have init : H 0 (Array.replicate m d) := ⟨Array.size_replicate,by simp⟩
  have step (i) (hi : i < m) a (ha : H i a) :
      H (i+1) (stage f i x a).1 ∧ (stage f i x a).2 ≤ c+2 := by
    simp only [stage,Cost.bind,Cost.write]
    obtain ⟨ok,cost⟩ := price i hi
    refine ⟨⟨Array.size_setIfInBounds.trans ha.1,?_⟩,by omega⟩
    intro j hj
    have lt := hi.trans_eq ha.1.symm
    by_cases eq : i = j
    · subst j
      exact ⟨_,by simp [lt],ok⟩
    simpa [eq] using ha.2 j (by omega)
  obtain ⟨done,cost⟩ := loop_bound H init step
  simp only [cells,Cost.bind,alloc]
  refine ⟨⟨done.1,done.2⟩,?_⟩
  simp only [Nat.mul_add] at cost ⊢
  omega

theorem produce_spec (d : Y) (len : Formula Bit n) (f : X × ℕ → Run Y) :
    ∃ C, ∀ x (P : ℕ → Y → Prop) c,
    (∀ i < n x, P i (f (x,i)).1 ∧ (f (x,i)).2 ≤ c) →
    let z := produce d len f x
    Written z.1 (n x) P ∧ z.2 ≤ C+n x*(c+7) := by
  obtain ⟨C,b⟩ := len.bounded
  refine ⟨C+4,?_⟩
  intro x P c price
  have := b x
  obtain ⟨ok,time⟩ := cells_spec d P price
  simp only [produce,Cost.bind,len.value]
  exact ⟨ok,by omega⟩

end GMP.Near.Short
