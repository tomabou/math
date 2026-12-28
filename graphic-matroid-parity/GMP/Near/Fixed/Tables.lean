import GMP.Near.Fixed.Formula

/-!
# Tabulating scalar formulas

The source is retained, the output tables are fresh, and each actual
array position is filled through the same uniform checked loop.
-/

namespace GMP.Near.Fixed

open GMP.Cost GMP.Reduction.ArrayCode GMP.Shell

variable {F X Y Z : Type} [Field F] [DecidableEq F] {sizeOf : X → ℕ} {value : X × ℕ → Y}

structure Exact (n : ℕ) (f : ℕ → Y) (a : Array Y) : Prop where
  size : a.size = n
  cell : ∀ i < n, a[i]? = some (f i)

def table (n : Formula F sizeOf) (p : Formula F value) (d : Y) (x : X) :=
  Cost.bind (n.run x) fun size => fill d size (fun i => p.run (x,i))

def both (f : X → Run Y) (g : X → Run Z) (x : X) :=
  Cost.bind (f x) fun y =>
  Cost.bind (g x) fun z =>
  ret (y,z)

theorem checkedTable (n : Formula F sizeOf) (p : Formula F value) (d : Y) :
    Checked F (fun x => keep x (table n p d x)) := by
  have read : Reads F (fun x : X => fun i => p.run (x,i)) := p.check
  have init := checkedFill (n := fun z : X × ℕ => z.2) (d := fun _ => d)
    (.snd .arg) (.lit p.check.scalar d) (read.focus (.fst .arg))
  have out := Checked.output init (.split .fst .arg)
  exact letKeep n.check out

theorem checkedBoth {f : X → Run Y} {g : X → Run Z}
    (a : Checked F (fun x => keep x (f x))) (b : Checked F (fun x => keep x (g x))) :
    Checked F (fun x => keep x (both f g x)) := by
  have endMove : Move F (fun z : Y × X × Z => (z.2.1,z.1,z.2.2)) :=
    .comp .unassoc (.comp (.split .swap .arg) .assoc)
  exact .pipe a (.pipe (.input .swap (.frame b)) (.value endMove))

theorem table_spec (n : Formula F sizeOf) (p : Formula F value) (d : Y) :
    ∃ C : ℕ, ∀ x, let y := table n p d x
      Exact (sizeOf x) (fun i => value (x,i)) y.1 ∧ y.2 ≤ C*(sizeOf x+1) := by
  obtain ⟨a,run⟩ := n.bounded
  obtain ⟨c,price⟩ := p.bounded
  refine ⟨a+c+11,?_⟩
  intro x
  obtain ⟨sz,get,cost⟩ := fill_spec (n := sizeOf x) (g := fun i => p.run (x,i)) d
    (fun _ _ => price _)
  simp only [table,Cost.bind,n.value]
  refine ⟨⟨sz,?_⟩,?_⟩
  · intro i hi
    rw [get i hi,p.value]
  have h := run x
  have b : sizeOf x*(c+7) ≤ (a+c+11)*sizeOf x :=
    (Nat.mul_le_mul_left (sizeOf x) (by omega : c+7 ≤ a+c+11)).trans_eq (Nat.mul_comm ..)
  rw [Nat.mul_succ]
  omega

theorem both_spec {P : X → Y → Prop} {Q : X → Z → Prop} {n : X → ℕ}
    {f : X → Run Y} {g : X → Run Z}
    (a : ∃ C : ℕ, ∀ x, P x (f x).1 ∧ (f x).2 ≤ C*(n x+1))
    (b : ∃ C : ℕ, ∀ x, Q x (g x).1 ∧ (g x).2 ≤ C*(n x+1)) :
    ∃ C : ℕ, ∀ x, let z := both f g x
      (P x z.1.1 ∧ Q x z.1.2) ∧ z.2 ≤ C*(n x+1) := by
  obtain ⟨A,a⟩ := a
  obtain ⟨B,b⟩ := b
  refine ⟨A+B+2,?_⟩
  intro x
  obtain ⟨p,s⟩ := a x
  obtain ⟨q,t⟩ := b x
  simp only [both,Cost.bind,ret,Nat.add_mul]
  exact ⟨⟨p,q⟩,by omega⟩

end GMP.Near.Fixed
