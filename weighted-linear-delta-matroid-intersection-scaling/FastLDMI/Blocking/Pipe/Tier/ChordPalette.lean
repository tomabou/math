import FastLDMI.Blocking.Pipe.Tier.ChordClasses
import FastLDMI.Blocking.Pipe.Tier.CircuitCoarse

/-! # The least coarsening grouping all true masks is still a palette -/

open Finset LDMI
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Chord
open Micro Arms.Dag Spool Control
open MM (Result)
noncomputable section

set_option synthInstance.maxSize 2000
variable {I K D : Type} [LinearOrder I] [Field K] [DecidableEq K]
    {T S U V L H : Finset I} {A : I → I → K}
    {i j k : I} {x : I → K} {χ φ ψ : I → I}
    {o : Arms.Dag.Order I} {r : Room o}
    {g : Circuit I} {e : Gate I} {a b n m : ℕ} {l : List ℕ}

variable {t : ℕ → Option I} {p : ℕ → Bool} {u v : Option I} {c : List (I × I)}

open Directory
variable [Fintype I] {z : Directory I}


def rules (u : List (Finset I)) (χ : I → I) := ∀ U ∈ u, SameClass χ U

theorem merge_iff (p : Palette A S L φ) (u : U ⊆ L \ S) :
    Coarse (L \ S) (over (L \ S) φ U) χ ↔ Coarse (L \ S) φ χ ∧ SameClass χ U := by
  constructor
  · intro h
    exact ⟨(recolored _ _ _).trans h,fun _ x _ y => h _ (u x) _ (u y)
      (repaint_eq (clustered u x) (clustered u y))⟩
  exact fun ⟨a,b⟩ => Wire.merged p a u b

theorem painted (d : Guide A S L) (p : Palette A S L φ) (u : List (Finset I))
    (x : ∀ U ∈ u, ∃ q, Dye A S L U q) :
    ∃ ψ, Palette A S L ψ ∧ ∀ χ,
      Coarse (L \ S) ψ χ ↔ Coarse (L \ S) φ χ ∧ rules u χ := by
  induction u generalizing φ with
  | nil => exact ⟨φ,p,fun _ => by simp [rules]⟩
  | cons U u ih =>
    obtain ⟨q,h⟩ := x U (.head _)
    obtain ⟨ψ,v,w⟩ := ih (φ:=over (L \ S) φ U) (p.merge d h) (fun _ a => x _ (.tail _ a))
    refine ⟨ψ,v,fun χ => ?_⟩
    rw [w,merge_iff p h.sub]
    simp only [rules,List.forall_mem_cons,and_assoc]

theorem via_palette (p : Palette A S L φ) (h : Canonical (L \ S) ψ)
    (a : Coarse (L \ S) φ ψ) (b : Coarse (L \ S) ψ φ) :
    Palette A S L ψ := by
  refine ⟨fun _ m => in_fiber.mpr ⟨h.root _ m,h.fixed _ m⟩,h.low,fun i m => ?_⟩
  rw [Subset.antisymm (b.apply m) (a.apply m)]
  exact p.valid i m

theorem color_ok (d : Guide A S L) (p : Palette A S L φ) {b : Lite.Chart D I K}
    {w : Option (Hit D I K)} (e : b.Encodes A S L φ ψ w)
    (h : Canonical (L \ S) χ)
    (s : ∀ y, Coarse (L \ S) χ y ↔ Coarse (L \ S) φ y ∧ Circuit.grouped b.board b.roots y) :
    Palette A S L χ ∧ Coarse (L \ S) φ χ ∧ Coarse (L \ S) ψ χ ∧
      b.Selects (L \ S) χ w := by
  obtain ⟨u,x,v⟩ := e.groups
  obtain ⟨α,c,t⟩ := painted d p u x
  obtain ⟨m,o⟩ := (s χ).mp .refl
  obtain ⟨q,y⟩ := (t α).mp .refl
  have a := (t χ).mpr ⟨m,(v χ m).mp o⟩
  have j := (s α).mpr ⟨q,(v α q).mpr y⟩
  exact ⟨via_palette c h a j,m,e.selected χ m o⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Chord
