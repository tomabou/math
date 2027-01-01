import FastLDMI.TS2.Transfer.Gram

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2.Transfer
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
set_option synthInstance.maxSize 1800
variable {V U G K : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype U] [DecidableEq U] [Fintype G] [DecidableEq G]
  {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
  {X : Info V K} {h b i j : V} {r f : V → K} {t D : Finset V} {l : ℤ}
  {y : Store V K} {g : V → G} {heads : Heads g} {s : Shelf heads K}
open Star (unitVec unit_dot dot_unit)
variable {T : Matrix U V K} {J : Finset U}

theorem Link.kernel (e : Link B h b r) (u : Arms.apart T J id {h,b}) :
    Reg (gram (Arms.attach id T) (B + Gauge.spoke b r)) (({h,b} : Finset V).disjSum J) ↔
      KernelTest (gram T B) J (T *ᵥ B h) (T *ᵥ r) := by
  let m : Border.Duo J (inr : U → V ⊕ U) (inl h) (inl b) :=
    ⟨Sum.inr_injective.injOn,fun z => e.diff (Sum.inl.inj z),
      fun _ _ => Sum.inr_ne_inl,fun _ _ => Sum.inr_ne_inl⟩
  have f : ({h,b} : Finset V).disjSum J = J.image inr ∪ {inl h,inl b} := by
    ext (i|i) <;> simp
  have w : ∀ i ∈ J, T i b = 0 := fun i a => u i a b (by simp)
  rw [f,← Border.erase (neg_ne_zero.mpr (one_ne_zero : (1:K) ≠ 0)),neg_one_smul]
  apply m.transport (gram_alt _ e.open_alt)
  · change unitVec K h ⬝ᵥ (B + Gauge.spoke b r) *ᵥ unitVec K b = 0
    rw [unit_dot,show ((B + Gauge.spoke b r) *ᵥ unitVec K b) h =
      (B + Gauge.spoke b r) h ⬝ᵥ unitVec K b from rfl,dot_unit,add_apply,
      e.far,Gauge.atTail _ _ _ e.tail,e.head,neg_zero,zero_add]
  · intro i hi
    change unitVec K h ⬝ᵥ (B + Gauge.spoke b r) *ᵥ T i = _
    rw [unit_dot]
    exact e.edge _ (w _ hi)
  · intro i _
    change unitVec K b ⬝ᵥ (B + Gauge.spoke b r) *ᵥ T i = _
    rw [unit_dot]
    exact e.touch _
  intro i a j c
  rw [neg_apply,neg_neg]
  exact Link.block _ _ (w _ a) (w _ c)


end
end FastLDMI.TS2.Transfer
