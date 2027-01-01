import FastLDMI.Tier.Tiny.Finish

/-! # Price transfer for all external contacts including arbitrary location fares -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Tiny
open Polar Arbor Sectional Trail
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}

variable {δ : ℤ} {w w' : Work V K} {R : Matrix V V K} {l : List V}
    {E : Matrix (V ⊕ V) V K} {g : V → V} {S : Finset V}

variable {alg : FastLDMI.Small.Patch V (V ⊕ V) K} {t : ℕ}


variable {I : Type} {g₀ : V → I} {f : I → I → ℤ}

theorem transfer (price : Fares g₀ f x.q X) (p : ∀ i, g₀ (x.m i) = g₀ i)
    (v : Aligned x.m A) (k : Respects x.q y.q A⁻¹) :
    Fares g₀ f y.q (Table.inBasis A X) := by
  intro i j b
  rw [Table.inBasis,Matrix.mul_apply] at b
  obtain ⟨a,_,b⟩ := exists_ne_zero_of_sum_ne_zero b
  obtain ⟨b,r⟩ := mul_ne_zero_iff.mp b
  rw [Matrix.mul_apply] at b
  obtain ⟨z,_,b⟩ := exists_ne_zero_of_sum_ne_zero b
  obtain ⟨h,u⟩ := mul_ne_zero_iff.mp b
  rw [transpose_apply] at h
  have e := price u
  rw [←p z,←p a,v.inverse h,v.inverse r,p,p] at e
  exact e.trans (add_le_add (k h) (k r))

def setB (x : Store V K) (X : Matrix V V K) : Store V K := {x with B := X}

theorem replaceB (a : Cache P Y All x L) (e : Alt X)
    (b : Between x.m X) (p : Respects (-x.q) x.q X) :
    Cache P Y All (setB x X) L := by
  refine ⟨⟨a.fixed,a.faces,a.block,fun _ _ _ _ z => p z,
    fun i j _ _ => e.skew i j,fun i _ => e.diag i,?_⟩,a.stored⟩
  exact fun i j _ _ z w => z (b i j w)

theorem prepend (a : Cache P Y All x L) (e : Alt X)
    (b : Between x.m X) (p : Respects (-x.q) x.q X) :
    Cache P Y All (setB x (X+x.B)) L := by
  have v : Alt x.B := ⟨fun i => a.diag i trivial,fun i j => a.skew i j trivial trivial⟩
  refine replaceB a (Frontier.alt_sum e v) ?_ ?_
  · intro i j t
    have z : x.B i j = 0 := by_contra fun n => a.border i j trivial trivial n t
    rw [Matrix.add_apply,b i j t,z,add_zero]
  intro i j t
  by_cases r : X i j = 0
  · rw [Matrix.add_apply,r,zero_add] at t
    exact a.price i j trivial trivial t
  exact p r

structure Transition (m : ℕ) (δ : ℤ) (Q : Book V K) (Y : Bin V K) (x y : Store V K)
    (L M : Polar.Change V K) (A : Matrix V V K) : Prop where
  cache : Cache Q Y All y M
  normal : Normal m Y All y
  clear : Clear Y All y δ
  roots : ∀ i, x.m (y.m i) = x.m i
  unit : IsUnit A.det
  aligned : Aligned x.m A
  above : Respects x.q y.q A⁻¹
  single : ∀ i, Q.mate i = i → y.q i = x.q i
  law : slide y.B * M = Polar.basis A * (slide x.B * L)
  crossing : ∀ i j, x.m i ≠ x.m j → y.B i j = Table.inBasis A x.B i j

end
end FastLDMI.Tier.Tiny
