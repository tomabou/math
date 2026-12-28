import GMP.Trail.Fill
import GMP.Outer.Scales

/-!
# Preparing a path lookup table by doubling
-/

namespace GMP.Trail

open GMP.Cost GMP.Graphic GMP.Near.Fixed

variable {C i j k a b N : ℕ} {f : ℕ → ℕ} {l u v : List ℕ}

variable {p : Bank} {d : Atlas}

abbrev Index := ℕ × Atlas

def create (z : (ℕ × ℕ) × Bank) := Cost.extend z z.1.2 ((0,0,0) : Jump)

theorem create_checked : Checked Bit create := by certify_cost

def make (z : Bank × ℕ) : Run Index :=
  Cost.bind (Cost.size z.1) fun c =>
  Cost.bind (Cost.add z.2 1) fun r =>
  Cost.bind (Cost.mul r c) fun n =>
  Cost.bind (create ((z.2,n),z.1)) fun p =>
  Cost.bind (Cost.frame fill (p.1.1.1,p.1.1.2,p.1.2,p.2)) fun a =>
  ret (a.1,a.2.2)

theorem make_checked : Checked Bit make := by certify_cost [create_checked,fill_checked]

def width (z : Bank × ℕ) := GMP.Reduction.ArrayCode.keep z.1 (Outer.bits z.2)

def build (p : Bank) : Run Index :=
  Cost.bind (Cost.size p) fun c => Cost.bind (width (p,c)) make

theorem width_checked : Checked Bit width := by
  have h := Outer.checkedBits (E := Bank × ℕ) (F := Bit) (.snd .arg)
  exact .output h (q := fun z => (z.1.1,z.2)) (by certify_cost)

theorem build_checked : Checked Bit build := by certify_cost [width_checked,make_checked]

structure Built (p : Bank) (z : Index) : Prop where
  amount : z.1 = Time.width p.size
  bank : z.2.1 = p
  ready : Ready z.2 z.1

theorem make_eq (p : Bank) (j : ℕ) :
    let n := (j+1)*p.size
    let z := fill (n,p,Array.replicate n (0,0,0))
    make (p,j) = ((j,z.1.2),9+3*n+z.2) := by
  simp only [make,create,Cost.size,Cost.bind,Cost.add,Cost.mul,Cost.extend,Cost.alloc,Cost.frame,ret]
  exact Prod.ext rfl (by dsimp; omega)

theorem build_eq (p : Bank) :
    let z := make (p,Time.width p.size)
    build p = (z.1,3+(Outer.bits p.size).2+z.2) := by
  simp only [build,width,GMP.Reduction.ArrayCode.keep,Cost.bind,Cost.size,(Outer.bits_spec _).1]
  exact Prod.ext rfl (by dsimp; omega)

theorem build_spec :
    ∃ r, ∀ p : Bank, Built p (build p).1 ∧ (build p).2 ≤ r*(1+p.size)*(1+Time.width p.size) := by
  obtain ⟨b,rate⟩ := assembler.bounded
  refine ⟨b+30,fun p => ?_⟩
  let j := Time.width p.size
  let n := (j+1)*p.size
  let q : Phase := (n,p,Array.replicate n (0,0,0))
  obtain ⟨_,eq,_,ok,cost⟩ := progress rate q n (by simp [q])
  have bnd : p.size ≤ 2^j := (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
    ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl)
  change (fill q).1.2.1 = p at eq
  change Filled (fill q).1.2 n at ok
  change (fill q).2 ≤ 1+n*(b+4) at cost
  rw [build_eq,make_eq]
  refine ⟨⟨rfl,eq,?_⟩,?_⟩
  · exact Filled.ready (d := (fill q).1.2) (j := j) (by rw [eq]; exact ok) (by rwa [eq])
  change 3 + (Outer.bits p.size).2 + (9+3*n+(fill q).2) ≤ (b+30)*(1+p.size)*(1+j)
  have spare := (Outer.bits_spec p.size).2
  change _ ≤ 7+9*j at spare
  have id : (b+30)*(1+p.size)*(1+j) = (b+30)*(1+j) + n*(b+30) := by
    unfold n
    ring
  rw [Nat.mul_add n] at cost
  rw [id,Nat.mul_add n, Nat.add_mul b 30]
  omega

end GMP.Trail
