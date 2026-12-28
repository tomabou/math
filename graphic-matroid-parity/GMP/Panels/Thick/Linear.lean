import GMP.Panels.Thick.Tables

namespace GMP.Panels.Thick

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset
variable {X Y Z S : Type} {w m n : X → ℕ} {f : X → Y} {g : X → Z}
  {step : (X × ℕ) × S → S} {init : X → S}

/-!
# Passes having a linear number of charged updates

An upper bound polynomial in the bit size is shared by all executions.
The pass length remains a separate factor throughout.
-/

structure Linear (w m : X → ℕ) (f : X → Y) where
  run : X → Run Y
  checked : Checked Bit (fun x => GMP.Reduction.ArrayCode.keep x (run x))
  value : ∀ x, (run x).1 = f x
  time : ∃ B, Poly w B ∧ ∀ x, (run x).2 ≤ B x * (m x+1)

namespace Linear

def reserve (cap : Code w n) : Code w (fun x => blank (n x)) where
  run x := Cost.bind (cap.run x) Sparse.reserve
  checked := .pipe cap.checked (.frame Sparse.reserve_checked)
  value x := by rw [bind_val,cap.value]; rfl
  time := cap.time.plus 7

theorem ample (b c m : ℕ) : b + c * (m+1) + 1 ≤ (b+c+1)*(m+1) := by
  simp only [Nat.add_mul,Nat.one_mul]
  have : b ≤ b*(m+1) := by rw [Nat.mul_succ]; omega
  omega

def build (seed : Code w init) (c : Code w m) (p : Edit (fun z : X × ℕ => w z.1) step) :
    Linear w m (fun x => Micro.sweep (fun i y => step ((x,i),y)) (init x) (m x)) where
  run x := Cost.bind (seed.run x) (fun u => Edit.acted c p (x,u))
  checked := .pipe seed.checked (Edit.checkedActed c p)
  value x := by rw [bind_val,seed.value,Edit.acted_eq]
  time := by
    obtain ⟨B,h,fee⟩ := Edit.acted_price c p
    refine ⟨_,(seed.time.add h).plus 1,fun x => ?_⟩
    rw [bind_cost]
    exact (Nat.add_le_add_right (Nat.add_le_add_left (fee (x,(seed.run x).1)) _) _).trans
      (ample _ _ _)

def cast (p : Linear w m f) {g : X → Y} (eq : ∀ x, f x = g x) : Linear w m g :=
  ⟨p.run,p.checked,fun x => (p.value x).trans (eq x),p.time⟩

def stretch (p : Linear w m f) {u : X → ℕ} (a : Poly w u)
    (le : ∀ x, m x + 1 ≤ u x * (n x + 1)) : Linear w n f where
  run := p.run
  checked := p.checked
  value := p.value
  time := by
    obtain ⟨B,b,fee⟩ := p.time
    refine ⟨_,b.mul a,fun x => (fee x).trans ?_⟩
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (le x)

def both (p : Linear w m f) (q : Linear w m g) : Linear w m (fun x => (f x,g x)) where
  run := Fixed.both p.run q.run
  checked := checkedBoth p.checked q.checked
  value x := by simp only [Fixed.both,Cost.bind,p.value,q.value,ret]
  time := by
    obtain ⟨B,b,fee⟩ := p.time
    obtain ⟨C,c,cost⟩ := q.time
    refine ⟨_,(b.add c).plus 2,fun x => ?_⟩
    simp only [Fixed.both,Cost.bind,ret,Nat.add_mul,Nat.mul_succ]
    have := fee x
    have := cost x
    rw [Nat.mul_succ] at *
    omega

end Linear
end GMP.Panels.Thick

