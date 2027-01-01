import FastLDMI.Shade.Suffix

open Matrix Finset Sum
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Shade
open Arbor Polar Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {D J : Finset V} {R S : Rep V K} {T : Table V K} {r s : U} {A : Matrix V V K}
open Small Isle
variable {τ : Twig V K} {t n B : ℕ} {d : Motion.Decision V K}
open Stability
open Motion
variable {F : V → Answer V K} {Z : V → Matrix V V K} {z : Answer V K}

structure Stamp (V K : Type) where
  scope : Finset V
  hub : V
  twig : Twig V K

abbrev quiet (D C : Finset V) := Disjoint D C

def put (D C : Finset V) (h : V) (τ : Twig V K) (s : List (Stamp V K)) :=
  if quiet D C then ⟨C,h,τ⟩ :: s else s

def visit (D : Finset V) (i : V) (C : Finset V) (h : V) : Twig V K → List (Stamp V K)
  | .point | .pair _ _ => []
  | .fork l f b a => put D C h (.fork l f b a)
      (visit D i (part C b.m (b.m i)) (b.m i) (a (b.m i)))

def travel (D C : Finset V) (i : V) (x : Store V K) :=
  visit D i (part C x.m (x.m i)) (x.m i) (x.nodes (x.m i))

theorem put_drop (D C : Finset V) (h : V) (τ : Twig V K) (s : List (Stamp V K)) :
    Close 1 (put D C h τ s) s := by
  unfold put; split
  · exact Close.cons .. 
  exact Close.equal rfl

theorem put_edit (D C : Finset V) (h : V) (τ τ' : Twig V K) (s : List (Stamp V K)) :
    Close 1 (put D C h τ s) (put D C h τ' s) := by
  unfold put; split
  · exact Close.edit .. 
  exact Close.equal rfl

theorem put_hot (d : ¬ quiet D C) (h : V) (τ : Twig V K) (s : List (Stamp V K)) :
    put D C h τ s = s := if_neg d

theorem marked (a : j ∈ C) (c : j ∈ D) : ¬ quiet D C :=
  fun p => disjoint_left.mp p c a

theorem travel_tree (D C : Finset V) (i h : V) (q : V → ℤ) (τ : Twig V K) :
    travel D C i (tree h q τ) = visit D i C h τ := by
  have e : part C (fun _ : V => h) h = C := by ext; simp
  simp only [travel,tree,e]

theorem travel_fork (g : ¬quiet D C) (h : V) (x : Store V K) (i : V) (f : V → K) (l : ℤ) :
    visit D i C h (.fork l f x.toBed x.nodes) = travel D C i x := by
  rw [visit,put_hot g]; rfl


end
end FastLDMI.Shade
