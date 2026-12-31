import Rank2.Forest.ExposureCrown

/-! Decoding a first-phase move by three comparisons and
one bounded query. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose.Play
open Internal Internal.Cut
open Rank2.Prime (Edge H)
open scoped Classical

variable {m i j n b c f : ℕ} {K : Type} [Field K]
    {x y u v r t k l w : Fin m} {W Z : Cells m K}
    {X Y : Set (Fin m)}

variable {G : Roads m} {q : Game m} {P Q : Claim m}


def alternatives (v u r t : Fin m) : Claim m :=
  fun _ _ W => Fork W v t r ∨ Fork W u t r

def progress (v u r t : Fin m) : Claim m :=
  fun _ _ W => Switch W v u t ∨ Fork W v t r ∨ Fork W u t r

namespace Rules
variable (h : Rules G q)
include h

theorem adjoin (B : Crown x y r) (hu : u ∈ B.X) (ht : t ∉ B.X) (hr : t ≠ r)
    (hb : LeadsTo P B.top)
    (hf : ∀ {K : Type} [Field K] {W : Cells m K}, P K W → Fork W u t r)
    (hk : B.Next q i b) :
    q i b P := by
  obtain ⟨D,hj⟩ := B.tree.next hu t
  refine h.infer (fun e => Crown.Holds.extend (hb e) hr.symm D hj (hf e))
    (hk (B.extend hr.symm D) ?_)
  change B.X.ncard < (insert t B.X).ncard
  rw [Set.ncard_insert_of_notMem ht]
  omega

theorem addOne (B : Crown x y r) (hv : v ∈ B.X) (hu : u ∈ B.X)
    (ht : t ∉ B.X) (hr : t ≠ r) (hk : B.Next q i b) :
    q i (1+(1+b)) (add B.top (alternatives v u r t)) := by
  apply h.testLarge v t
  · apply h.check (Trio v t r)
    refine h.adjoin B hv ht hr (fun e => e.1.1.1) ?_ hk
    intro K _ W e
    have he := e.1.1.1.adjacent _ hv
    have ht : Edge W t r := Or.elim e.1.1.2 (fun f => f.right) (fun f => f.right)
    exact fork_iff.mp (Good.fork e.2 (x := 0) (u := 1) (r := 2) he ht e.1.2)
  exact h.pay (by omega) (h.adjoin B hu ht hr (fun e => e.1.1)
    (fun e => Or.resolve_left e.1.2 (fun f => e.2 f.large)) hk)

theorem progressed (B : Crown x y r) (he : (v,u) ∈ B.tree.arcs)
    (ht : t ∉ B.X) (hr : t ≠ r) (hi : i ≤ m) (hb : second m ≤ b)
    (hk : B.Next q i b) :
    q i (1+(1+(1+(1+b)))) (add B.top (progress v u r t)) := by
  have ha := h.addOne B (B.tree.inside he) (B.tree.inside (B.tree.symm he)) ht hr hk
  have hz := h.pay (show second m ≤ 1+(1+b) by omega) (h.turn v u r t hi)
  apply h.testEdge v t
  · apply h.testEdge u t
    · exact h.infer (fun e => ⟨e.1.1.1, Or.resolve_left e.1.1.2 (fun d =>
        d.elim (fun a => a.2 e.2) (fun a => a.2 e.1.2))⟩) ha
    exact h.infer (fun e => ⟨e.1.1.1.linked he,.inl ⟨e.1.2,e.2⟩⟩) hz
  apply h.testEdge u t
  · exact h.infer (fun e => ⟨e.1.1.1.linked he,.inr ⟨e.2,e.1.2⟩⟩) hz
  exact h.infer (fun e => ⟨e.1.1.1, Or.resolve_left e.1.1.2 (fun d =>
    d.elim (fun a => e.1.2 a.1) (fun a => e.2 a.1))⟩) ha

theorem grow (B : Crown x y r) (he : (v,u) ∈ B.tree.arcs)
    (ht : t ∉ B.X) (hr : t ≠ r) (h₀ : LeadsTo P B.top)
    (hn : LeadsTo P (bad v r u t)) (hf : LeadsTo P (fits v r u l))
    (hl : LeadsTo P (edge t l)) (hi : i < m)
    (hb : second m ≤ b) (hk : B.Next q (i+1) b) :
    q i (m+(1+(1+(1+(1+b))))) P := by
  refine h.move (StepOne v u r t l) B.save (by omega) B.size ?_
    (h.progressed B he ht hr hi hb hk)
  exact fun e hs hh => ⟨Crown.Holds.keep (h₀ e) hs,hh.five ((h₀ e).linked he) (hn e)
    (hf e) (hl e)⟩

end Rules
end Rank2.Expose.Play

