import NR53.OriginalPrice

/-! Height consistency of the stored lengths. Length zero at a
settled state is equivalent to an empty stack. -/
set_option autoImplicit false
namespace NR53.Phys
open Finset Front
variable {F : Type} {n : ℕ} {x y : Pile F}

def TrueBelow (x : Pile F) := ∀ i < x.2.1, (x.2.2 i).1 = 0 ↔ i = 0

structure TrueDepth (x : Pile F) : Prop where
  head : x.1 = 0 ↔ x.2.1 = 0
  below : TrueBelow x

theorem TrueDepth.same (a : TrueDepth x) (q : Pile.Same x y) : TrueDepth y := by
  refine ⟨by rw [← q.len,← q.height]; exact a.head,?_⟩
  intro i h
  rw [← q.height] at h
  rw [← q.cells _ h]
  exact a.below i h

theorem TrueDepth.add [Field F] (a : TrueDepth x) {d : ℕ} (p : 0 < d)
    (k : ℕ) (v : F) (z : Data F) (u : ℕ) : TrueDepth (Pile.add x d k v z u) := by
  refine ⟨by simp [Pile.add,p.ne'],?_⟩
  intro i w
  change i < x.2.1+1 at w
  by_cases h : i = x.2.1
  · simp only [h,Pile.add,store,↓reduceIte]; exact a.head
  simp only [Pile.add,store,ite_eq_right h]
  exact a.below _ (by omega)

theorem TrueDepth.resize (a : TrueDepth x) {d : ℕ} (u : d = 0 ↔ x.1 = 0) :
    TrueDepth (Pile.resize x d) := ⟨u.trans a.head,a.below⟩

theorem TrueBelow.pop (a : TrueBelow x) (v : 0 < x.2.1) : TrueDepth (Pile.pop x) := by
  refine ⟨a _ (Nat.sub_lt v (by decide)),?_⟩
  exact fun i w => a i (lt_of_lt_of_le w (Nat.sub_le x.2.1 1))

theorem original_base [Field F] (a : TrueDepth x) (w : x.2.1 = 0) (i j : Fin n) (p : ℤ) :
    originalPrice i j p x = p := by
  simp [originalPrice,adjust,buried,w,a.head.mpr w]

end NR53.Phys
