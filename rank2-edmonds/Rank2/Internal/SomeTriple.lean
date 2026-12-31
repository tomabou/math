import Rank2.Internal.Triangle

/-! Search several triangle instances, retaining a triangle from any
successful test. The list of tests may depend on the problem size. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal

variable {I K : Type} [Fintype I] [Field K] [DecidableEq K] {g : Gauge K}
    {A B : Wire} {x : A K} {m w h : ℕ}

theorem Yields.tab {p : I → Code A B} {R : I → B K → Prop}
    (hp : ∀ i, Yields g (p i) x (R i) w h) :
    Yields g (.tab p) x (fun v => ∀ i, R i (v i)) (Fintype.card I*(w+2)) h := by
  unfold Yields at hp
  choose y hy hr using hp
  exact ⟨y,Cost.table hy,hr⟩

namespace BoolMM
open Code Cut Frag

variable [Online.Numbered I]

def first (I : Type) [Fintype I] [Online.Numbered I] (o : Fin m) : Code (Table I (Result m)) (Result m) :=
  seek (fun i => .seq (.atIdx .arg i) .fst) (fun i => .atIdx .arg i) (word false o o o)

theorem first_ok (g : Gauge K) (o : Fin m) {T : I → Test m}
    (v : Table I (Result m) K) (hv : ∀ i, Found (T i) (v i)) :
    Yields g (first I o) v (Found (fun a b c => ∃ i, T i a b c)) (Fintype.card I*3+4) 0 := by
  have h := Cost.arg (A := Table I (Result m)) (g := g) (x := v) (h := 0)
    (fun _ => ⟨trivial,trivial,trivial,trivial⟩)
  refine Yields.seek (T := fun i => (v i).1 = true)
    (fun i => Tests.make (h.get i).left Iff.rfl)
    (fun i hi => ⟨_,(h.get i).weaken (by decide) le_rfl,
      fun _ => ⟨i,(hv i).1 hi⟩,fun hf => False.elim (by simp [hi] at hf)⟩)
    (fun hn => ⟨_,word_ok ..,by simp,?_⟩)
  rintro _ a b c ⟨i,ht⟩
  exact (hv i).2 (by simpa using hn i) a b c ht

def multiple (o : Fin m) (p : I → Code A (Result m)) : Code A (Result m) :=
  .seq (.tab p) (first I o)

def multipleW (n w : ℕ) := n*(w+2)+(n*3+4)

theorem multiple_ok {T : I → Test m} {U : Test m} {p : I → Code A (Result m)}
    (o : Fin m) (hp : ∀ i, Yields g (p i) x (Found (T i)) w h)
    (he : ∀ i t j, U i t j ↔ ∃ a, T a i t j) :
    Yields g (multiple o p) x (Found U) (multipleW (Fintype.card I) w) h := by
  obtain ⟨y,hy,hr⟩ := Yields.tab hp
  have e : U = fun i t j => ∃ a, T a i t j := by ext; exact he ..
  rw [e]
  exact (Yields.seq hy (first_ok g o y hr)).weaken le_rfl (by omega)

end BoolMM
end Rank2.Internal
