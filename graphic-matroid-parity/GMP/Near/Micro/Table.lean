import GMP.Near.Micro.Iterate

/-!
# Enumerating every address of a finite table

The address is a loop index, including when its interpretation
would be invalid. A bound on the entry algorithm applies to every
address and does not rely on the intended use of that entry.
-/

namespace GMP.Near.Micro

open GMP.Cost GMP.Near.Fixed GMP.Reduction.ArrayCode GMP.Queries.Digit GMP.Near.Short

variable {X Y : Type} {w n : X → ℕ} {f : X × ℕ → Y}

def enumerate (d : Y) (num : Code w n) (p : Code (fun v : X × ℕ => w v.1) f) (x : X) :=
  Cost.bind (num.run x) (Short.cells d p.run x)

theorem checkedEnumerate (s : Scalar Bit Y) (d : Y) (num : Code w n)
    (p : Code (fun v : X × ℕ => w v.1) f) :
    Checked Bit (fun x => keep x (enumerate d num p x)) := by
  have pre : Move Bit (fun z : ℕ × (X × ℕ) × Array Y => (z.2.1.2,z.1,z.2.1.1,z.2.2)) := by
    certify_cost
  have post : Move Bit (fun z : ℕ × X × Array Y => ((z.2.1,z.1),z.2.2)) := by certify_cost
  have step := Checked.output (.input pre (.frame (Short.checkedStage s p.checked))) post
  have work := checkedLoop (n := fun z : X × ℕ => z.2) (body := fun i x => Short.stage p.run i x.1)
    (.snd .arg) step
  have go := Checked.pipe (.extend s (.snd .arg) (.lit s d)) work
  exact .pipe num.checked (.output go (.split .fst .arg))

structure Table (n : ℕ) (f : ℕ → Y) (a : Array Y) : Prop where
  size : a.size = n
  cell : ∀ i < n, a[i]? = some (f i)

theorem Table.read {n : ℕ} {f : ℕ → Y} {a : Array Y}
    (t : Table n f a) (d : Y) (i) (lt : i < n) : a[i]?.getD d = f i := by
  rw [t.cell i lt,Option.getD_some]

theorem enumerate_spec (d : Y) (num : Code w n) (p : Code (fun v : X × ℕ => w v.1) f) :
    ∃ c k, ∀ x,
    let y := enumerate d num p x
    Table (n x) (fun i => f (x,i)) y.1 ∧ y.2 ≤ c*(w x+1)^k*(n x+1) := by
  obtain ⟨C,D,price⟩ := p.time
  have bound : Poly w (fun x => C*(w x+1)^D) := ⟨C,D,fun _ => le_rfl⟩
  obtain ⟨A,B,pay⟩ := (num.time.add bound).plus 11
  refine ⟨A,B,?_⟩
  intro x
  obtain ⟨t,time⟩ := cells_spec (m := n x) (c := C*(w x+1)^D)
    (x := x) (f := p.run) d (fun i y => y = f (x,i))
    (fun i _ => ⟨p.value _,price _⟩)
  simp only [enumerate,Cost.bind,num.value]
  refine ⟨⟨t.size,?_⟩,?_⟩
  · intro i hi
    obtain ⟨_,eq,rfl⟩ := t.cell i hi
    exact eq
  have one := pay x
  dsimp only at one
  have le := Nat.mul_le_mul_left (n x) (show C*(w x+1)^D+7 ≤ A*(w x+1)^B by omega)
  rw [Nat.mul_comm,Nat.succ_mul]
  omega

end GMP.Near.Micro
