import FastLDMI.Tier.Tiny.Twin

/-! # A replacement certificate on a single old root -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Tiny
open Polar Arbor Sectional Trail
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {v : Twig V K} {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


open Trial
open scoped Classical
variable {δ : ℤ} {R : Matrix V V K} {z : Store V K}

structure Slice (m : ℕ) (δ : ℤ) (Q : Book V K) (Y : Bin V K) (c : V → Prop)
    (x y : Store V K) (L M : Polar.Change V K) (A : Matrix V V K) : Prop where
  cache : Cache Q Y c y M
  normal : Normal m Y c y
  clear : Clear Y c y δ
  price : ∀ i j, c i → c j → A⁻¹ i j ≠ 0 → x.q i ≤ y.q j
  single : ∀ i, c i → Q.mate i = i → y.q i = x.q i
  map : BlockLaw c x y L M A

theorem Slice.copy (a : Slice m δ Q Y c x y L M A) (tr : Twin c y z)
    (mem : EqualOn (c ∘ slot) N M) (update : EqualOn c R A)
    (back : EqualOn c R⁻¹ A⁻¹) :
    Slice m δ Q Y c x z L N R := by
  refine ⟨tr.cache a.cache mem,tr.normal a.cache a.normal,tr.clear a.cache a.clear,?_,?_,?_⟩
  · intro i j t u w
    rw [tr.q _ u]; rw [back _ _ t u] at w
    exact a.price _ _ t u w
  · exact fun i t k => (tr.q _ t).trans (a.single _ t k)
  unfold BlockLaw
  dsimp only
  have e := Span.subtype c
  rw [eq_sub e tr.contact,eq_block e mem,eq_sub e update]
  exact a.map

theorem Slice.same (a : Cache Q Y c x L) (v : Normal m Y c x)
    (u : Clear Y c x δ) (w : ∀ i j, c i → c j → x.B i j = 0) :
    Slice m δ Q Y c x x L L 1 := by
  refine ⟨a,v,u,?_,fun _ _ _ => rfl,?_⟩
  · intro i j p q b
    have e : i = j := by simpa [one_apply] using b
    rw [e]
  unfold BlockLaw
  dsimp only
  have e := Span.subtype c
  have t : Trial.EqualOn c x.B 0 := w
  rw [eq_sub e t,restrict_one e,basis_one]
  simp

theorem Slice.active (a : Cache Q Y c y M) (v : Normal m Y c y)
    (u : Clear Y c y δ) (w : ∀ i, c i → Q.mate i ≠ i)
    (k : Piece c x y L M A) : Slice m δ Q Y c x y L M A :=
  ⟨a,v,u,k.price,fun i t b => (w _ t b).elim,k.map⟩

end
end FastLDMI.Tier.Tiny
