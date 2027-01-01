import FastLDMI.Arms.TJ.Shield.Voice

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Shield

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K} {A H : Site V K}
    {s t D : Finset V} {g f x y r : V → K} {i j : V}
    {k n q c : ℕ} {F : TF.Book V K n} {p : Fin n} {E : TF.Engine V K}
    {G : TF.Book V K n} {e : Fin n} {Q : V → ℤ} {a : K}
    {u : ℕ → Bool}

variable {I : Type} [Fintype I] [LinearOrder I] {C : Board I K} {Q : I → ℤ}
    {z : ℤ} {x y : Symbol I K} {r t : Term I K} {i j k a b : I}
    {L A J w g h : Finset I} {φ ψ : I → I} {P : Script I K}
    {marks : List (Mark I K)} {tag : I × I} {v : Label I K}
    {T : List (I × I)} {S : List (Script I K)}

namespace Coherent

theorem voiced (h : Coherent C Q) (w : Probe (symbols C) A L φ i j J ψ P) :
    Voiced Q P := by
  cases w with
  | gone | same | none => trivial
  | left => exact ⟨_,(h.tone i).term⟩
  | right => exact ⟨_,(h.tone j).term⟩
  | merge _ _ _ _ t => have y := h.duel t (h.tone _);exact y

theorem probe (h : Coherent C Q) (w : Probe (symbols C) A L φ i j J ψ P)
    (e : v ∈ P.deck marks tag) : ∃ z, Uses Q z v.2.f := (h.voiced w).deck e

theorem series (h : Coherent C Q) (w : Series (symbols C) A L φ T J ψ S)
    (e : v ∈ publish T S) : ∃ z, Uses Q z v.2.f := by
  induction w with
  | nil => simp [publish] at e
  | cons v _ ih =>
    rw [publish,List.mem_append] at e
    exact e.elim (h.probe v) ih

theorem sheet {q : V → ℤ} {f : I → V → K} {d : I → Finset V}
    {F : TF.Book V K (publish T S).length}
    (h : Coherent C Q) (w : Series (symbols C) A L φ T J ψ S)
    (g : TF.Sheet C f d (publish T S) F) (t : ∀ i, Fiber s q (Q i) (f i)) :
    ∀ i, Mono s q (F.arm i) := by
  intro i
  obtain ⟨_,m⟩ := h.series w (List.get_mem _ i)
  rw [g.arm]
  exact (m.linear t).mono

end Coherent

end Shield

end
end FastLDMI.Arms.TJ
