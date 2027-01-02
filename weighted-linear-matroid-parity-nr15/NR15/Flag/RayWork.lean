import NR15.Flag.RayBand

/-! Read both the end-of-segment rows and every pivot row. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Debt
open NR53 Finset
open scoped Classical
variable {A B C D i j k l m n o p r s t u v w : ℕ}
variable {X Y Z : Rule} {q : ℕ → ℕ}
variable {F : Type} [Field F] [DecidableEq F] {x : Shear.Chart F}
    {f g : Mem (ℤ × ℤ)} {a b d : ℤ}

open Shear

def trace (x : Shear.Chart F) := (applied x,table (keyed x))

structure Ray (x : Shear.Chart F) (n : ℕ) : Prop extends Regular x where
  witness : ∃ q, Loose x q
  pos : 0 < limit x
  inner : len x ≤ limit x
  width : min (cols x) (size x) ≤ limit x * limit x
  horizontal : cols x ≤ n
  vertical : size x ≤ n

def power (x : Shear.Chart F) (A B : ℕ) := value (rays (bands x)) A B 0 (len x)

theorem Ray.fits (z : Ray x n) (A B : ℕ) :
    ∃ c p, A*c + B*p ≤ 8*power x A B ∧ Fits x n c p := by
  obtain ⟨c,p,u,y⟩ := (optimal (rays (bands x)) A B 0 (len x)).shear
  exact ⟨c,p,u,z.toRegular,z.witness,fun q => (load_at x q).trans_le (y q),z.pos,
    z.inner,z.width,z.horizontal,z.vertical⟩

theorem Ray.left (z : Ray x n) (h : i < size x) (v : j < cols x) :
    (trace x).1 i j = step x (len x) i j := by
  obtain ⟨_,_,_,r⟩ := z.fits 0 0
  exact apply_spec r h v

theorem Ray.right (z : Ray x n) (h : t < len x) (v : j < cols x) :
    (trace x).2 t j = step x t (tip x t) j := by
  have m : Regular (keyed x) := ⟨z.inside,z.diag⟩
  exact primary m t h j v

variable {δ : ℝ} {ι : Type*} {X : ι → Shear.Chart F}
    {N P Q V D₀ : ι → ℕ}

def rayPrice (δ : ℝ) (x : Shear.Chart F) (D v : ℕ) :=
  ((limit x*limit x:ℕ):ℝ)^δ *
    ((2*(shortBill (size x) (cols x) (len x) (limit x) 0 0 0 + 8*D*v):ℕ):ℝ)

theorem ray_fit (s : (size x+len x+2)*cols x ≤ D*A)
    (h : n*limit x ≤ D*B)
    (u : A*i+B*j ≤ 8*v) :
    shortPrice δ (size x) (cols x) (len x) (limit x) n i j ≤ rayPrice δ x D v := by
  unfold rayPrice shortPrice
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Nat.cast_le.mpr
  apply Nat.mul_le_mul_left
  have y : (size x+len x+2)*cols x*i + n*limit x*j ≤ 8*D*v :=
    (Nat.add_le_add (Nat.mul_le_mul_right i s) (Nat.mul_le_mul_right j h)).trans
      (by rw [Nat.mul_assoc D,Nat.mul_assoc D B,← mul_add,mul_comm 8,mul_assoc]
          exact Nat.mul_le_mul_left _ u)
  unfold shortBill
  nlinarith only [y]

theorem paid_trace (q : 0 < δ)
    (f : ∀ i, Ray (X i) (N i))
    (s : ∀ i, (size (X i)+len (X i)+2)*cols (X i) ≤ D₀ i*P i)
    (h : ∀ i, N i*limit (X i) ≤ D₀ i*Q i)
    (v : ∀ i, power (X i) (P i) (Q i) ≤ V i) :
    Paid F X (trace ∘ X) (fun i => rayPrice δ (X i) (D₀ i) (V i)) := by
  choose c p u b using fun i => (f i).fits (P i) (Q i)
  have y := shortClaim q X N c p b
  have k := fun i => shortRoom (b i).ready q.le
  have t := pay_table (fun i => keyed (X i)) N c p (fun i => (b i).ready)
  have t' := ((pay_keyed X).mono (fun i => (k i).box)).seq (t.mono (fun i => (k i).pivots))
  exact (y.pair t').mono fun i => ray_fit (s i) (h i)
    ((u i).trans (Nat.mul_le_mul_left _ (v i)))

end NR15.Flag.Debt

