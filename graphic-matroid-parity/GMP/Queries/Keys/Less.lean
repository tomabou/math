import GMP.Queries.Keys.Sum
import GMP.Time.Lookup

/-!
# One scalar comparison as a shared search

A strict inequality is witnessed by the largest different binary
digit. A tag is a digit position and the key is the quotient above
it. The digit and quotient are obtained by arithmetic alone.
-/

namespace GMP.Queries.Keys

open GMP.Cost GMP.Structures

def cut (h x : ℕ) := x % 2^h

theorem cut_lt (h x : ℕ) : cut h x < 2^h :=
  Nat.mod_lt _ (Nat.pow_pos (by decide))

theorem cut_exact {h x : ℕ} (e : x < 2^h) : cut h x = x := Nat.mod_eq_of_lt e

theorem largest {h x y : ℕ} (hx : x < 2^h) (hy : y < 2^h) :
    x < y ↔ ∃ i < h, x/2^i%2 = 0 ∧ y/2^i%2 = 1 ∧ x/2^i/2 = y/2^i/2 := by
  constructor
  · intro e
    induction h generalizing x y with
    | zero => simp at hx hy; omega
    | succ h ih =>
      rw [pow_succ] at hx hy
      by_cases lt : x/2 < y/2
      · obtain ⟨i,hi,t⟩ := ih (x := x/2) (y := y/2) (by omega) (by omega) lt
        refine ⟨i+1,by omega,?_⟩
        simpa only [Nat.div_div_eq_div_mul,pow_succ'] using t
      refine ⟨0,by omega,?_⟩
      simp only [pow_zero,Nat.div_one]
      omega
  · rintro ⟨i,_,a,b,c⟩
    by_contra bad
    have : y / 2^i ≤ x / 2^i := Nat.div_le_div_right (Nat.le_of_not_lt bad)
    omega

def atDigit (r : ℕ) : Side ℕ .atom :=
  fun z =>
  Cost.bind (Chunk.scale z.1.1) fun bound =>
  Cost.bind (Chunk.scale z.1.2) fun place =>
  Cost.bind (Cost.mod z.2 bound.2) fun x =>
  Cost.bind (Cost.div x place.2) fun n =>
  Cost.bind (Cost.mod n 2) fun b =>
  Cost.bind (Cost.eq b r) fun ok =>
  Cost.bind (Cost.div n 2) fun k =>
  ret (ok,k)

def less : Test ℕ ℕ := ⟨.atom,ret,atDigit 0,atDigit 1⟩

def same : Side ℕ .atom :=
  fun z =>
  Cost.bind (Chunk.scale z.1.1) fun bound =>
  Cost.bind (Cost.mod z.2 bound.2) fun x =>
  ret (true,x)

def equal : Test ℕ ℕ := ⟨.atom,fun _ => ret 1,same,same⟩

theorem atDigit_checked (r : ℕ) : Checked Bit (atDigit r) := by
  certify_cost [Chunk.scale_checked (F := Bit)]

theorem same_checked : Checked Bit same := by certify_cost [Chunk.scale_checked (F := Bit)]

theorem digit_eval (r h i x : ℕ) :
    atDigit r ((h,i),x) = ((decide (cut h x / 2^i % 2 = r),cut h x / 2^i / 2),
      14+4*h+4*i) := by
  simp only [atDigit,Cost.bind,Chunk.scale_eq,Cost.mod,Cost.div,Cost.eq,ret,cut]
  congr 1
  omega

theorem same_eval (h i x : ℕ) : same ((h,i),x) = ((true,cut h x),4+4*h) := by
  simp only [same,Cost.bind,Chunk.scale_eq,Cost.mod,ret,cut]
  congr 1
  omega

theorem less_small : less.Small := by
  have bd (r : ℕ) : Bounded (atDigit r) ret (fun h => 14+8*h) := by
    refine ⟨atDigit_checked _,?_⟩
    intro h i hi x
    change i < h at hi
    rw [digit_eval]
    exact ⟨lt_of_le_of_lt ((Nat.div_le_self _ _).trans (Nat.div_le_self _ _)) (cut_lt h x),
      by dsimp only; omega⟩
  exact ⟨_,(Poly.const 14).add ((Poly.const 8).mul .arg),.value (.take .index .arg),
    fun h => by simp [less,ret]; omega,bd 0,bd 1⟩

theorem equal_small : equal.Small := by
  have bd : Bounded same (fun _ => ret 1) (fun h => 4+4*h) := by
    refine ⟨same_checked,?_⟩
    intro h i _ x
    rw [same_eval]
    exact ⟨cut_lt h x,le_rfl⟩
  exact ⟨_,(Poly.const 4).add ((Poly.const 4).mul .arg),
    .value (.take .index (.lit .index 1)),fun h => by simp [equal,ret]; omega,bd,bd⟩

@[simp] theorem hit_less (h x y : ℕ) : less.Hit h x y ↔ cut h x < cut h y := by
  simp only [Test.Hit,less,ret,Agree,digit_eval,decide_eq_true_eq]
  exact (largest (cut_lt h x) (cut_lt h y)).symm

@[simp] theorem hit_equal (h x y : ℕ) : equal.Hit h x y ↔ cut h x = cut h y := by
  simp [Test.Hit,equal,ret,Agree,same_eval]
  exact Iff.rfl

end GMP.Queries.Keys
