import FastLDMI.Amber.Pick

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Amber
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
variable {v : Axis V}  {Z : Matrix V W K} {ρ : List (Event V K)}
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


variable {kern : MM.Kernels} {z₀ : Answer V K} {d₀ : ℕ}



open Glen
variable {root : V} {tail : List (Event V K)} {top₀ : Event V K} {a₀ : Option V}


def released (M : ℕ) (D C : Finset V) (h : V) (q : V → ℤ)
    (l : ℤ) (f : V → K) (x : Store V K) :=
  (Balance.cutCost M D C (Rise.crown h q l f x) x).toNat

/-- The list used in the lowering pass determines the main child at each step.
    The final set I, and all bases, occur only in the proof. -/
inductive Road (M R : ℕ) (P Q : Input V K) (D E : Finset V) :
    Finset V → V → (V → ℤ) → Matrix V V K → Twig V K → List (Event V K) → Finset V → ℕ → Prop
  | stop {C h q L l f x B}
      (w : Frame M R P Q D E C h q L l f x B)
      (a : ∀ i, ¬ Large M E.card D (part C x.m i)) :
      Road M R P Q D E C h q L (.fork l f x.toBed x.nodes) [stamp C h l f x.toBed] C
        (released M D C h q l f x)
  | down {C h q L l f x B i r I t}
      (w : Frame M R P Q D E C h q L l f x B)
      (s : Road M R P Q D E (part C x.m i) i x.q B (x.nodes i) r I t) :
      Road M R P Q D E C h q L (.fork l f x.toBed x.nodes) (stamp C h l f x.toBed :: r) I
        (released M D C h q l f x + t)

namespace Road
variable (s₀ : Road M R P Q D E C h q L τ r I t)
include s₀

theorem base : Base M R P Q D E C h q L τ := by
  cases s₀ with
  | stop w _ | down w _ => exact w.toBase

theorem last : Large M E.card D I ∧ I ⊆ C := by
  induction s₀ with
  | stop w => exact ⟨w.big,Subset.rfl⟩
  | down _ _ ih => exact ⟨ih.1,ih.2.trans (Small.smaller ..)⟩

theorem shape : ∃ o t, r = o::t ∧ o.scope = C ∧ o.hub = h := by
  cases s₀ <;> exact ⟨_,_,rfl,rfl,rfl⟩

theorem inside : ∀ o ∈ r, o.scope ⊆ C ∧ I ⊆ o.scope := by
  induction s₀ with
  | stop w =>
    intro o d
    rw [List.mem_singleton.mp d];exact ⟨Subset.rfl,Subset.rfl⟩
  | down w z ih =>
    intro o d
    rcases List.mem_cons.mp d with e|e
    · rw [e]
      exact ⟨Subset.rfl,z.last.2.trans (Small.smaller ..)⟩
    exact ⟨(ih o e).1.trans (Small.smaller ..),(ih o e).2⟩

theorem room : r.length + I.card ≤ C.card+1 := by
  induction s₀ with
  | stop => simp [add_comm]
  | @down C h q L l f x B i r I t w _ ih =>
    have d := Small.decrease w.branch i
    rw [List.length_cons]
    omega

theorem length : r.length ≤ C.card := by
  have := s₀.room
  have := s₀.last.1.size
  omega

end Road


end
end FastLDMI.Amber
