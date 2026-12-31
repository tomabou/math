import Rank2.OnlineLocal.Guard
import Mathlib.Data.List.TakeDrop

/-! Recovery from an ordinary finite sequence of natural numbers.
The second argument to `read` is an erased specification. A valid file
need not encode the proofs or even determine a unique erased index. -/
set_option autoImplicit false
namespace Rank2.Device.File
open Online
variable {A B : Type}

class Codec (A : Type) where
  put : A → List ℕ
  read : ∀ w : List ℕ, ∀ s : Guard A, put s.spec = w → {x : A // x = s.spec}

export Codec (put)

instance : Codec ℕ where
  put n := [n]
  read w s e := ⟨w.headD 0,by rw [←e];rfl⟩

/-- The two fields of a logical guard are both erased. -/
instance : Codec (Guard A) where
  put _ := []
  read _ s _ := ⟨⟨s.spec.fits,s.spec.unique⟩,rfl⟩

def pair (x y : List ℕ) := x.length :: (x ++ y)
def left : List ℕ → List ℕ
  | [] => []
  | n :: t => t.take n
def right : List ℕ → List ℕ
  | [] => []
  | n :: t => t.drop n

@[simp] theorem left_pair (x y : List ℕ) : left (pair x y) = x := by simp [pair,left]
@[simp] theorem right_pair (x y : List ℕ) : right (pair x y) = y := by simp [pair,right]

@[macro_inline] def pull [Codec A] (w : List ℕ) (x : A) (e : put x = w) :
    {z : A // z=x} :=
  let r := Codec.read w (Guard.wrap x) (by rw [Guard.spec_wrap];exact e)
  ⟨r.val,r.property.trans (Guard.spec_wrap _)⟩

instance [Codec A] [Codec B] : Codec (A × B) where
  put x := pair (put x.1) (put x.2)
  read w s e :=
    let r := pull (left w) s.spec.1 (by rw [←e,left_pair])
    let t := pull (right w) s.spec.2 (by rw [←e,right_pair])
    ⟨(r.val,t.val),by rw [r.property,t.property]⟩

/-- Represent a record by its data fields, with proof fields restored
from the image condition. -/
@[instance_reducible] def via [Codec B] (f : A → B) (g : ∀ b : B, (∃ x, f x = b) → A)
    (h : ∀ x, g (f x) ⟨x,rfl⟩ = x) : Codec A where
  put x := put (f x)
  read w s e :=
    let r := pull w (f s.spec) e
    ⟨g r.val ⟨s.spec,r.property.symm⟩,
      by
        suffices ∀ b (e : f s.spec = b), g b ⟨s.spec,e⟩ = s.spec from this _ r.property.symm
        rintro _ rfl
        exact h _⟩

end Rank2.Device.File
