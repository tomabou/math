import GMP.Near.Virtual.Setup
import GMP.Near.Fixed.Pipeline

/-!
# Inverting the probe-free event order

The generic tree permutation routine uses one-based names. The
event order is zero-based. Only the inverse table has the offset.
-/

namespace GMP.Near.Cascade

open GMP.Cluster GMP.Near.Radix GMP.Cost GMP.Shell GMP.Reduction.ArrayCode

def index (a : Array ℕ) (j : ℕ) := load a (j-1)+1

def inverseAt (a : Array ℕ) (e : ℕ) := load a (e+1)-1

def indexRun (a : Array ℕ) (j : ℕ) :=
  Cost.bind (Cost.sub j 1) fun i =>
  Cost.bind (Cost.read a i 0) fun x =>
  Cost.add x 1

def inverse (a : Array ℕ) :=
  Cost.bind (Cost.size a) fun n => Order.invert n (indexRun a)

def Inverse (a t : Array ℕ) := ∀ e < a.size, inverseAt t e = position a e

variable {n i j : ℕ} {a t : Array ℕ}

theorem permutes (p : Permutation n a) : Order.Permutes n (index a) := by
  constructor
  · rintro i ⟨lo,hi⟩
    exact ⟨Nat.succ_pos _,p.valid _ (show i-1 < n by omega)⟩
  rintro e ⟨lo,hi⟩
  obtain ⟨j,hj,eq⟩ := p.onto (e-1) (by omega)
  exact ⟨j+1,⟨Nat.succ_pos _,hj⟩,by rw [index,Nat.add_sub_cancel,eq]; omega⟩

theorem checkedInverse {F : Type} [Field F] [DecidableEq F] :
    Checked F (fun a => keep a (inverse a)) := by
  have reads : Reads F indexRun := by unfold Reads indexRun; certify_cost
  have step := Order.checkedInvert (n := fun z : Array ℕ × ℕ => z.2) (.snd .arg)
    (reads.focus (.fst .arg))
  unfold inverse
  exact letKeep (.size .arg) (.output step (.split .fst .arg))

theorem inverse_spec (p : Permutation n a) :
    Inverse a (inverse a).1 ∧ (inverse a).2 ≤ 10+14*n := by
  obtain ⟨spec,cost⟩ := Order.invert_spec (key := indexRun a) (c := 5) (permutes p)
    (fun _ _ => rfl) (fun _ _ => le_rfl)
  simp only [inverse,Cost.bind,Cost.size,p.size]
  refine ⟨?_,by omega⟩
  intro e he
  have lt := p.pos_lt (he.trans_eq p.size)
  have eq := spec.get (position a e+1) ⟨Nat.succ_pos _,lt⟩
  rw [index,Nat.add_sub_cancel,p.get_pos (he.trans_eq p.size)] at eq
  rw [inverseAt,eq,Nat.add_sub_cancel]

end GMP.Near.Cascade
