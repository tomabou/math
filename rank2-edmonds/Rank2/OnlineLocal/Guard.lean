import Rank2.Online.Program

/-!
A logical argument, represented by a singleton predicate in the
index type. Both fields of a Guard are erased. The only use of the
unique logical element is in specifications. The evaluator does not
receive an object of the guarded type, even for a very large or
noncomputable program index. This permits separate compilation of
subroutines without fully expanding their callers by macro inlining.
-/
set_option autoImplicit false
namespace Rank2.Online
universe u v

structure Guard (A : Type u) where
  fits : A → Prop
  unique : ∃! x, fits x

namespace Guard
variable {A : Type u}

noncomputable def spec (g : Guard A) : A := Classical.choose g.unique

@[macro_inline] def wrap (x : A) : Guard A :=
  ⟨fun y => y=x,x,rfl,fun _ h => h⟩

theorem spec_wrap (x : A) : (wrap x).spec = x := (Classical.choose_spec (wrap x).unique).1

@[macro_inline] def call {P : A → Type v} (f : ∀ g : Guard A, P g.spec) (x : A) : P x :=
  Eq.mp (congrArg P (spec_wrap x)) (f (wrap x))

end Guard
end Rank2.Online
