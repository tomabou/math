import FastLDMI.Tier.Tiny.Tie

/-! # Reattaching the external table at its original prices -/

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

theorem change_price (p : Respects (-x.q) x.q X) (a : Aligned x.m A)
    (u : Respects x.q y.q A⁻¹) :
    Respects (-y.q) y.q (Table.inBasis A X) := by
  have e : Fares (fun _ : V => ()) (fun _ _ => 0) x.q X := by
    intro i j n
    have k := p n; rw [Pi.neg_apply] at k; dsimp only; omega
  have v := transfer e (fun _ => rfl) a u
  intro i j n
  have b : 0 ≤ y.q i + y.q j := v n
  rw [Pi.neg_apply]; omega

theorem Repair.rejoin (v : Repair m δ Q Y (setB x 0) y L M A)
    (z : Cache P Y All x L) :
    Transition m δ Q Y x (setB y (Table.inBasis A x.B + y.B)) L M A := by
  have a : Alt x.B := ⟨fun i => z.diag _ trivial,fun i j => z.skew _ _ trivial trivial⟩
  have b : Between x.m x.B := fun i j t => by_contra fun n => z.border _ _ trivial trivial n t
  have w : Between y.m (Table.inBasis A x.B) := by
    intro i j e
    refine between_basis (g:=x.m) v.aligned b i j ?_
    change (setB x 0).m i = (setB x 0).m j
    rw [← v.roots i,← v.roots j,e]
  have u : Respects (-x.q) x.q x.B := fun _ _ n => z.price _ _ trivial trivial n
  have k := change_price (x:=x) (y:=y) u v.aligned v.above
  refine ⟨prepend v.cache (Table.inBasis_alt a _) w k,v.normal,v.clear,v.roots,v.unit,
    v.aligned,v.above,v.single,?_,?_⟩
  · change slide (Table.inBasis A x.B + y.B) * M = _
    rw [←slide_mul,Matrix.mul_assoc,v.law,←Matrix.mul_assoc,←Matrix.mul_assoc,
      basis_slide v.unit]
    rfl
  intro i j n
  have d : y.B i j = 0 := by_contra fun k => n (v.internal k)
  change (Table.inBasis A x.B + y.B) i j = _
  rw [Matrix.add_apply,d,add_zero]

theorem Transition.position (s : Transition m δ Q Y x y L M A)
    (v : Placed g₀ f x.toBed) (zero : ∀ i, f (g₀ i) (g₀ i) = 0) :
    Placed g₀ f y.toBed := by
  refine ⟨fun i => ?_,?_⟩
  · rw [←v.fixed (y.m i),s.roots,v.fixed]
  intro i j u
  by_cases p : x.m i = x.m j
  · have e := s.cache.price i j trivial trivial u
    have h : g₀ i = g₀ j := by rw [←v.fixed i,←v.fixed j,p]
    rw [h,zero]; omega
  rw [s.crossing _ _ p] at u
  exact transfer (x:=x) (y:=y) v.price v.fixed s.aligned s.above u

end
end FastLDMI.Tier.Tiny
