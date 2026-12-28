import GMP.Four.Cuts

/-!
# Tree positions supported on one or two coordinates

The order of two coordinates is immaterial. Descriptions that
differ only by that ordering use the same support predicate.
-/

namespace GMP.Four

variable {V E : Type} {x y z r s t : E} {u v w : V} {Q : V → Prop}
variable {T : Tree V E}

inductive Support (E : Type) where
  | one : E → Support E
  | pair : E → E → Support E

namespace Support

def has : Support E → E → Prop
  | .one x, z => z = x
  | .pair x y, z => z = x ∨ z = y

instance : Membership E (Support E) := ⟨has⟩

def Valid : Support E → Prop
  | .one _ => True
  | .pair x y => x ≠ y

def Disjoint (A B : Support E) := ∀ x ∈ A, ∀ y ∈ B, x ≠ y

def Duo (A : Support E) (x y : E) := x ∈ A ∧ y ∈ A ∧ x ≠ y

def bit (A : Support E) (T : Tree V E) (u : V) := match A with
  | .one x => T.side x u
  | .pair x y => T.side x u ^^ T.side y u

def On (A : Support E) (T : Tree V E) (u v : V) := Path (A.bit T) u v

variable {A B : Support E}

theorem Disjoint.flip (p : Disjoint A B) : Disjoint B A :=
  fun y hy x hx => Ne.symm (p x hx y hy)

theorem Duo.swap (p : A.Duo x y) : A.Duo y x := ⟨p.2.1,p.1,p.2.2.symm⟩

theorem Duo.orient (p : A.Duo x y) : A = .pair x y ∨ A = .pair y x := by
  cases A with
  | one a =>
    change x = a ∧ y = a ∧ x ≠ y at p
    exact (p.2.2 (p.1.trans p.2.1.symm)).elim
  | pair a b =>
    change (x = a ∨ x = b) ∧ (y = a ∨ y = b) ∧ x ≠ y at p
    grind

theorem Duo.bit (p : A.Duo x y) (T : Tree V E) (u : V) :
    A.bit T u = (T.side x u ^^ T.side y u) := by
  rcases p.orient with rfl|rfl
  · rfl
  · exact Bool.xor_comm ..

theorem Duo.all (p : A.Duo x y) (hz : z ∈ A) : z = x ∨ z = y := by
  rcases p.orient with rfl|rfl
  · exact hz
  · exact Or.symm hz

theorem at_most_two (p : A.Valid) (hx : x ∈ A) :
    A = .one x ∨ ∃ y, A.Duo x y := by
  cases A with
  | one a =>
    change x = a at hx
    exact .inl (by rw [hx])
  | pair a b =>
    have d : (pair a b).Duo a b := ⟨.inl rfl,.inr rfl,p⟩
    change x = a ∨ x = b at hx
    rcases hx with rfl|rfl
    · exact .inr ⟨_,d⟩
    · exact .inr ⟨_,d.swap⟩

theorem On.exists (p : A.On T u v) : ∃ x ∈ A, T.Uses u v x := by
  cases A with
  | one a => exact ⟨a,rfl,p⟩
  | pair a b =>
    by_cases e : T.side a u = T.side a v
    · exact ⟨b,Or.inr rfl,fun h => p (congrArg₂ (fun a b : Bool => a ^^ b) e h)⟩
    · exact ⟨a,Or.inl rfl,e⟩

theorem even (h : A.Valid) (a : x ∈ A) (p : T.Uses u v x)
    (f : A.bit T u = A.bit T v) : ∃ y, A.Duo x y ∧ T.Uses u v y := by
  rcases at_most_two h a with rfl|⟨y,d⟩
  · exact (p f).elim
  rw [d.bit,d.bit] at f
  exact ⟨y,d,fun k => p ((xor_both f).mpr k)⟩

theorem varies (p : Varies (A.bit T) Q) : ∃ x ∈ A, T.Inside Q x := by
  obtain ⟨u,l,v,r,e⟩ := p
  obtain ⟨x,a,d⟩ := On.exists e
  exact ⟨x,a,u,l,v,r,d⟩

end Support
end GMP.Four
