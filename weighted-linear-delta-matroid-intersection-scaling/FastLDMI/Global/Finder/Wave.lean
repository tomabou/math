import FastLDMI.Global.Finder.Peak

/-! # Following all persistent labels on an interval of actual marked supports -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

namespace Pressure
open Shadow Inventory
variable {V A : Type} [Fintype V] {i : V} {L C M n : ℕ}

structure Wave (V : Type) where
  value : ℕ → V → ℕ
  bounded : ∀ L i, value L i ≤ 11

def blank (V : Type) : Wave V := ⟨fun _ _ => 0,fun _ _ => Nat.zero_le _⟩

def Advance (e : A → Test V) (g : A → ℕ) (a : Wave V) (x : A) (b : Wave V) :=
  ∀ L i, (e x).same i →
    L * (a.value L i + record e L i x) ≤ L * b.value L i + 12 * g x

inductive Follows (e : A → Test V) (g : A → ℕ) : Wave V → List A → Wave V → Prop
  | nil (a) : Follows e g a [] a
  | cons {x a b c xs} (u : Advance e g a x b) (v : Follows e g b xs c) :
      Follows e g a (x::xs) c

variable {e : A → Test V} {xs ys zs : List A} {x : A} {g : A → ℕ}
    {a b c : Wave V}

namespace Follows

theorem join (h : Follows e g a xs b) (k : Follows e g b ys c) :
    Follows e g a (xs++ys) c := by
  induction h with
  | nil => exact k
  | cons u _ ih => exact .cons u (ih k)

theorem split (h : Follows e g a (xs++ys) c) :
    ∃ b, Follows e g a xs b ∧ Follows e g b ys c := by
  induction xs generalizing a with
  | nil => exact ⟨_,.nil a,h⟩
  | cons x xs ih =>
    rw [List.cons_append] at h
    cases h with
    | cons u v =>
      obtain ⟨b,r,t⟩ := ih v
      exact ⟨b,.cons u r,t⟩

theorem total (h : Follows e g a xs b) (p : continuous e xs i) (L : ℕ) :
    L * (a.value L i + weighted (record e L i) xs) ≤
      L * b.value L i + 12 * weighted g xs := by
  induction h with
  | nil => simp [weighted]
  | @cons x a b c xs u v ih =>
    have d := u L i (p x List.mem_cons_self)
    have r := ih (fun y w => p y (List.mem_cons_of_mem _ w))
    simp only [weighted,List.map_cons,List.sum_cons,Nat.mul_add] at d r ⊢
    omega

theorem restrict (h : Follows e g a xs b) (p : ys <:+: xs) :
    ∃ c d, Follows e g c ys d := by
  obtain ⟨zs,ts,w⟩ := p
  subst xs
  obtain ⟨_,r,_⟩ := split h
  obtain ⟨_,_,s⟩ := split r
  exact ⟨_,_,s⟩

end Follows

end Pressure

end
end FastLDMI.Global.Finder
