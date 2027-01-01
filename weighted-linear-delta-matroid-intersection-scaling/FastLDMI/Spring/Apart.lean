import FastLDMI.Spring.Water

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Spring
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {path : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Stash
open Small Motion Stability Tower
open scoped Classical
variable {G : Finset V} {d : Decision V K} {α : ℤ} {μ : V → V}
variable {g : Grove.Code.Result V K} {o' : Event V K} {ζ : Option (Event V K)}
variable {W : Type} [Fintype W] [DecidableEq W] {Y : Matrix W V K}

open Crest Pulse
variable {v : Axis V} {w : Axis W} {Z : Matrix V W K} {ρ : List (Event V K)}
open Rise
variable {T : MM.Seed} {R β c y₀ u₀ v₀ : ℕ} {J : Finset V}
    {Z₀ : Matrix V W K} {fast : Bool}

variable {e₀ : Current.Entry V K} {l₀ l₁ l₂ : List (Current.Entry V K)} {x₀ : Store V K}
    {U : Type} [DecidableEq U] [Fintype U] {e : U → V} {Y₀ Y₁ : Matrix V V K}
    {g₀ : V → K} {f' : V → K}
variable {S : V → Answer V K} {Y₂ : V → Matrix V V K} {F : V → Store V K}


open Atlas
variable {X₀ X₁ X₂ X₃ : Ink V K} {H : Matrix V V K} {I : Finset V}
    {x₁ x₂ x₃ : Store V K}

variable {H₁ H₂ H₃ : Matrix V V K} {p₀ : V} {r : List (Event V K)} 
open Brook

variable {Z₂ Y₃ Z₃ : V → Matrix V V K} {F₁ : V → Store V K}


open Harbor
variable {p : ℕ} {is : List V} {u₁ u₂ : ℕ}


theorem commute (w : Shear.Legal J o) (t : Stays C H) (d : Disjoint C J)
    (X : Ink V K) (v : Axis V) :
    Harbor.load v o (move H X) = move H (Harbor.load v o X) := by
  have k := t.comm (stays_act w) d.symm
  simp only [Harbor.load,move_twice,k]
  refine Prod.ext ?_ ?_
  · rw [← move_twice];rfl
  rw [← move_twice]
  simp only [move,updateRow_mul,holds w t d]

theorem commutes (w : Shear.ListOK J r) (t : Stays C H) (d : Disjoint C J)
    (X : Ink V K) (v : Axis V) :
    cascade v r (move H X) = move H (cascade v r X) := by
  induction r generalizing X with
  | nil => rfl
  | cons o r ih => rw [cons,commute (w _ (.head _)) t d,cons,ih fun o g => w o (.tail _ g)]

def Prepared (v : Axis V) (n : ℕ) (r : List (Event V K)) (X Y : Ink V K) :=
  Sent v n 1 (cascade v r X) Y

namespace Prepared
variable (s₀ : Prepared v n r X₀ X₁)
include s₀

theorem applied (w : Shear.ListOK J r) :
    ∃ H, Stays J H ∧ X₁.1 = Hᵀ * X₀.1 * H := by
  refine ⟨_,stays_list w,?_⟩
  rw [show X₁.1 = _ from s₀.table,table,transpose_one,Matrix.one_mul,Matrix.mul_one];rfl

theorem next (w : Shear.ListOK J r) (t : Stays C H) (d : Disjoint C J)
    (p : Sent v n H X₁ X₂) : Prepared v n r (move H X₀) X₂ := by
  have h := Sent.trans s₀ p
  rw [Matrix.one_mul] at h
  rw [Prepared,commutes w t d]
  refine ⟨?_,?_⟩
  · rw [h.table,transpose_one,Matrix.one_mul,Matrix.mul_one];rfl
  intro i g
  rw [h.row _ g,Matrix.mul_one];rfl

theorem prior (w : Shear.ListOK J r) (d : Disjoint C J)
    (a : On P C L X₀.1) : On P C L X₁.1 := by
  obtain ⟨H,t,b⟩ := s₀.applied w
  rw [b];exact a.keep t d

omit s₀ in
theorem first (s : Prepared v n (o::r) X₀ X₁) :
    Prepared v n r (Harbor.load v o X₀) X₁ := s

end Prepared


end
end FastLDMI.Spring
