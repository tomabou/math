import FastLDMI.Shade.Match
import FastLDMI.Unroll.Tape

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
open Unroll
variable {s v w : List (Stamp V K)} {c : Stamp V K} {r r' : List (Event V K)}
  {X Y Z₁ : Stripe V K} {o : Event V K} {φ : Finset V → Bool}

def nesting (c d : Stamp V K) := d.scope ⊂ c.scope

structure Ordered (i : V) (s : List (Stamp V K)) : Prop where
  nest : s.Pairwise nesting
  on : ∀ c ∈ s, i ∈ c.scope

def above (s : List (Stamp V K)) (E : Finset V) :=
  s.countP (fun q => decide (E ⊆ q.scope))

def selected (φ : Finset V → Bool) (s : List (Stamp V K)) :=
  s.find? (fun c => φ c.scope)

def remain (φ : Finset V → Bool) (s : List (Stamp V K)) :=
  s.countP (fun c => !(φ c.scope))

def Calibrated (i : V) (R : ℕ) (s : List (Stamp V K)) (φ : Finset V → Bool) :=
  ∀ E, i ∈ E → (φ E = true ↔ R < above s E)

theorem upper_bound (p : (s ++ (c :: v)).Pairwise nesting) (e : c.scope ⊂ C) :
    above (s ++ (c :: v)) C ≤ s.length := by
  have w := (List.pairwise_cons.mp (List.pairwise_append.mp p).2.1).1
  have u : above (c :: v) C = 0 := by
    apply List.countP_eq_zero.mpr
    intro q a
    rw [decide_eq_true_eq]
    rcases List.mem_cons.mp a with rfl|b
    · exact e.2
    exact fun g => e.2 (g.trans (w q b).1)
  unfold above at *
  rw [List.countP_append,u,add_zero]
  exact List.countP_le_length

theorem lower_bound (p : (s ++ (c :: v)).Pairwise nesting) (e : C ⊆ c.scope) :
    s.length < above (s ++ (c :: v)) C := by
  have w := (List.pairwise_append.mp p).2.2
  have u : above s C = s.length := by
    apply List.countP_eq_length.mpr
    intro q a
    exact decide_eq_true (e.trans (w q a c (List.mem_cons_self ..)).1)
  unfold above at *
  rw [List.countP_append,u,List.countP_cons,if_pos (decide_eq_true e)]
  omega

theorem prefix_off (a : ∀ c ∈ s, φ c.scope = false) :
    selected φ (s ++ v) = selected φ v ∧ remain φ (s ++ v) ≤ s.length + remain φ v := by
  induction s with
  | nil => simp
  | cons c s ih =>
    obtain ⟨g,b⟩ := ih (fun q y => a q (.tail _ y))
    rw [List.cons_append,selected,List.find?_cons,a c (.head _)]
    simp only [Bool.false_eq_true,↓reduceIte,remain,List.countP_cons,a c (.head _),Bool.not_false,
      List.length_cons,if_true]
    unfold remain selected at *
    exact ⟨g,by omega⟩


end
end FastLDMI.Shade
