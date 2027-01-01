import FastLDMI.River.Edge

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.River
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
variable [DecidableEq K]

variable {r r' : Page V K} {rs rs' rs₀ : List (Page V K)} {p₀ p₁ p₂ p₃ : ℕ} {z₀ z₁ z₂ : ℕ}
open Current


namespace Flow
variable (s₀ : Flow M a D E v μ J x X₀ rs C y X₁ l₀ p₀ z₀)
include s₀

theorem extend : J ⊆ C ∧ J.card+rs.length ≤ C.card ∧ 0 < rs.length := by
  induction s₀ with
  | one e => exact ⟨e.sub,e.strict,Nat.succ_pos _⟩
  | more e _ ih =>
    refine ⟨e.sub.trans ih.1,?_,Nat.succ_pos _⟩
    rw [List.length_cons]
    have := e.strict
    omega

theorem line : Current.Line true M a D E J x C y l₀ z₀ := by
  induction s₀ with
  | one e => exact e.line
  | more e _ ih => exact .join e.line ih

theorem block : Stays C (applyAll l₀) := by
  induction s₀ with
  | one e => exact e.block
  | more e t ih =>
    rw [apply_join]
    exact (Atlas.widen e.block t.extend.1).mul ih

theorem exit : X₁ = move (applyAll l₀) X₀ := by
  induction s₀ with
  | one e => exact e.exit
  | more e t ih => rw [ih,e.exit,move_twice,apply_join]

omit s₀ in
theorem divide (s : Flow M a D E v μ J x X₀ (rs++rs') C y X₁ l₀ p₀ z₀)
    (g : 0 < rs.length) (h : 0 < rs'.length) :
    ∃ I u Y l₁ l₂ p₁ p₂ z₁ z₂, Flow M a D E v μ J x X₀ rs I u Y l₁ p₁ z₁ ∧
      Flow M a D E v μ I u Y rs' C y X₁ l₂ p₂ z₂ ∧ l₀ = l₁++l₂ ∧ p₀ = p₁+p₂ ∧ z₀ = z₁+z₂ := by
  induction rs generalizing J x X₀ l₀ p₀ z₀ with
  | nil => contradiction
  | cons i r ih =>
    rw [List.cons_append] at s
    have w : r++rs' ≠ [] := List.ne_nil_of_length_pos (by rw [List.length_append];omega)
    generalize e : r++rs' = b at s w
    cases s with
    | one k => exact (w rfl).elim
    | more a t =>
      rw [← e] at t
      cases r with
      | nil => exact ⟨_,_,_,_,_,_,_,_,_,.one a,t,rfl,rfl,rfl⟩
      | cons j l =>
        obtain ⟨_,_,_,_,_,_,_,_,_,q,u,rfl,rfl,rfl⟩ := ih t (Nat.succ_pos _)
        exact ⟨_,_,_,_,_,_,_,_,_,.more a q,u,(List.append_assoc ..).symm,
          (Nat.add_assoc ..).symm,(Nat.add_assoc ..).symm⟩
end Flow


end
end FastLDMI.River
