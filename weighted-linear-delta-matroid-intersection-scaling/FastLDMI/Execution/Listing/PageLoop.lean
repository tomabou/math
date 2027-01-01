import FastLDMI.Execution.Listing.Page
import FastLDMI.Execution.Subcall.Passes

/-! # Iterating the margin code with the exact sequence of operands -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Listing
open Subcalls Scaling Global Numeric Numeric.Machine Numeric.Dynamic
noncomputable section

set_option maxHeartbeats 300000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I : Type} {i m n r N u : ℕ}

namespace Page
open Subcalls.Pages
variable (w : Subcalls.Pages A B C) (R D : ℕ)

inductive Walk : B → ℕ → ℕ → C → Script (Arg A B) → Prop
  | done {y s p v q} (go : (w.walk R s y).val = (v,q))
      (stop : (decideNext R D p q).value = false) :
      Walk y s p (w.flush s p v).val (attempt w R D s p y ++ commit s p v)
  | more {y s p v q x l} (go : (w.walk R s y).val = (v,q))
      (yes : (decideNext R D p q).value = true)
      (tail : Walk v (increase R s).value q x l) :
      Walk y s p x (attempt w R D s p y ++ repeatStep ++ l)

variable {w R D}
variable {y : B} {s p : ℕ} {x z : C} {l k : Script (Arg A B)}

theorem agree {a b : B} {u v : ℕ} (h : (a,u) = (b,v)) :
    a = b ∧ u = v := Prod.mk.inj h

theorem Walk.single (a : Walk w R D y s p x l) (b : Walk w R D y s p z k) :
    x = z ∧ l = k := by
  induction a generalizing z k with
  | done go stop =>
    cases b with
    | done e w =>
      obtain ⟨rfl,rfl⟩ := agree (go.symm.trans e)
      exact ⟨rfl,rfl⟩
    | more e w =>
      obtain ⟨rfl,rfl⟩ := agree (go.symm.trans e)
      simp [stop] at w
  | more go yes t ih =>
    cases b with
    | done e w =>
      obtain ⟨rfl,rfl⟩ := agree (go.symm.trans e)
      simp [yes] at w
    | more e w' u =>
      obtain ⟨rfl,rfl⟩ := agree (go.symm.trans e)
      obtain ⟨rfl,rfl⟩ := ih u
      exact ⟨rfl,rfl⟩



end Page

end
end FastLDMI.Listing
