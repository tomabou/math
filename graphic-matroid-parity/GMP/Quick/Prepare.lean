import GMP.Quick.Combine
import GMP.Quick.Load

/-! # Selecting the radix and building the current tour index -/

namespace GMP.Tour.Quick

open GMP.Cost GMP.Reduction.ArrayCode GMP.Tour.History

variable {E F : Type} [Field F] [DecidableEq F]
variable {L Q bits n m t s i j : ℕ} {r : Times} {a : Store}
  {D : Data} {p : Table} {x : ℕ} {G : Instance (Fin n) (Fin m)}
  {rot : ℕ → ℕ} {onTree : ℕ → Bool}

open GMP.Panels.Thick
open GMP.Near.Geo
open GMP.Panels (Bit)
variable {d R : ℕ} {f : ℕ → ℕ} {buf : Sparse}


def exponent (bits : ℕ) := bits/256+1

def finish (u : (ℕ × ℕ) × Table) : Run Board :=
  Cost.bind (Cost.div u.1.2 256) fun t =>
  Cost.bind (Cost.add t 1) fun e =>
  Cost.bind (doubled e) fun R =>
  Cost.bind (Cost.add u.1.1 1) fun N =>
  Cost.bind (load ((R,N),u.2)) fun buf => ret ((R,N),u.2,buf)

def info (d : Data) : Info := d.1.2.2

def build (d : Data) : Run State :=
  Cost.bind (gather (info d) d.2) fun p =>
  keep d (finish (((info d).1,(info d).2.1),p))

attribute [local irreducible] doubled load gather

theorem finish_checked : Checked Bit finish := by
  unfold finish
  apply letChecked
  · certify_cost
  apply letChecked
  · certify_cost
  refine Checked.invoke (X := (Key × ℕ) × ℕ) (F := Bit)
    (q := fun z : ((Key × ℕ) × ℕ) × ℕ =>
      Cost.bind (Cost.add z.1.1.1.1.1 1) fun N =>
      Cost.bind (load ((z.2,N),z.1.1.1.2)) fun buf => ret ((z.2,N),z.1.1.1.2,buf))
    .index (.snd .arg) (checkedDoubled (F := Bit)) ?_
  apply letChecked
  · certify_cost
  have mv : Move Bit (fun z : ((((Key × ℕ) × ℕ) × ℕ) × ℕ) =>
      ((z.1.2,z.2),z.1.1.1.1.2)) := by certify_cost
  exact .input mv (.pipe load_checked (.value .assoc))

theorem summary_checked : Checked Bit (fun d : Data => keep d (gather (info d) d.2)) := by
  have mv : Move Bit (fun d : Data => (d.1,info d,d.2)) := by unfold info; certify_cost
  have back : Move Bit (fun z : Header × (Info × Store) × Table =>
      ((z.1,z.2.1.2),z.2.2)) := by certify_cost
  exact .input mv (.output (.frame gather_checked) back)

theorem build_checked : Checked Bit build := by
  have mv : Move Bit (fun z : Data × Table =>
    (z.1,((info z.1).1,(info z.1).2.1),z.2)) := by unfold info; certify_cost
  exact .pipe summary_checked (.input mv (.frame finish_checked))

def prepare : Routine Bit Data State := ⟨build,build_checked⟩

end GMP.Tour.Quick
