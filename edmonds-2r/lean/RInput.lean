import RComplete
import UInput

/-!
# Reading the sheets and writing a flat certificate

The result is an index and three separately allocated arrays with the
specified lengths. The rank is the first word of this result.
-/
set_option autoImplicit false
namespace SymbolicRank.Indexed
open Uniform Edmonds

abbrev stored {I X : Type} [Ix I] (R : Image X) : Image (I → X) :=
  fun a d => d.data.size = Ix.size I ∧ vec R a d ∧ d = .vec d.data

def indexArray {r n : ℕ} (a : Fin r → Fin n) : Word :=
  .vec (Array.ofFn fun i => .num (a i).val)

/-- The exact output layout, including all pair and array tags at rank zero. -/
def answerWord {m n p : ℕ} (a : Answer m n p) : Word :=
  .pair (.num a.rank) (.pair (indexArray a.rows) (.pair (indexArray a.cols) (indexArray a.labels)))

abbrev answer {m n p : ℕ} : Image (Answer m n p) :=
  fun a d => d = answerWord a

variable {E : Type} {γ : Env E} {m n p : E → ℕ}

private theorem stored_indexArray {r n : ℕ} {a : Fin r → Fin n} {d : Word}
    (h : stored idx a d) : d = indexArray a := by
  refine h.2.2.trans (congrArg Word.vec ?_)
  have sz : d.data.size = r := h.1
  refine Array.ext (sz.trans Array.size_ofFn.symm) ?_
  intro i hi _
  have e : d.atIdx i = .num (a ⟨i,hi.trans_eq sz⟩).val := h.2.1 ⟨i,hi.trans_eq sz⟩
  simpa only [Word.atIdx,getElem?_pos d.data i hi,Option.getD_some,Array.getElem_ofFn] using e

private def Reads.numbers {r : E → ℕ} {a : ∀ w, Fin (r w) → Fin (n w)}
    (h : Reads γ (fun w => stored idx (a w))) : Simple γ (fun w => indexArray (a w)) :=
  h.weaken (fun _ _ e => stored_indexArray e)

def Makes.copyArray {I X : E → Type} [∀ w, Ix (I w)] {a : ∀ w, I w → X w}
    {R : ∀ w, Image (X w)} (hi : Width γ I) (ha : VRead γ R a) :
    Makes γ (fun w => Job.copyArray (a w)) (fun w => stored (R w)) := by
  unfold Job.copyArray Job.tab
  refine (build (R := R) (f := fun w i => Pure.pure (a w (Ix.equiv.symm i))) hi ?_).bind ?_
  · intro D δ σ s i hidx
    exact Makes.pure (ha s _ (Index.ofAddress _ i hidx))
  · intro D δ σ s x hx
    refine Makes.pure (hx.weaken ?_)
    exact fun w _ hv => ⟨hv.1,(fun i => hv.2 (Ix.equiv i)),hv.3⟩

def Makes.writeAnswer {a : ∀ w, Answer (m w) (n w) (p w)} (hm : Num γ m)
    (ha : Reads γ (fun w => certRep (a w))) :
    Makes γ (fun w => Job.writeAnswer (a w)) (fun _ => answer) := by
  unfold Job.writeAnswer
  refine (visit γ).bind ?_
  intro D δ σ s _ _
  have h := ha.sub s
  refine (copyArray h.certRank h.certRows.vec).bind ?_
  intro T ε τ t x hx
  refine (copyArray (h.certRank.sub t) (h.certCols.vec.sub t)).bind ?_
  intro Z ζ ρ u y hy
  have d := s.trans (t.trans u)
  refine (copyArray (hm.sub d) (ha.certLabels.sub d)).bind ?_
  intro B β f b l hl
  have out := Simple.ap .pair (ha.certRank.sub (d.trans b))
    (Simple.ap .pair (hx.sub (u.trans b)).numbers (Simple.ap .pair (hy.sub b).numbers hl.numbers))
  exact Makes.pure out

def Index.sheet0 (γ : Env E) (m : E → ℕ) :
    Index γ (fun w => (none : Option (Fin (m w)))) := Num.lit 0

def Index.sheetNo {i : ∀ w, Fin (m w)} (h : Index γ i) :
    Index γ (fun w => some (i w)) := Num.succ h

def Makes.solve {D : ∀ w, Cells (m w) (n w) (p w) → Slot}
    {G : ∀ w, Fin (gridSize (m w)) → Slot}
    (hm : Num γ m) (hn : Num γ n) (hp : Num γ p) (hd : V γ D) (hg : V γ G) :
    Makes γ (fun w => Job.solve (D w) (G w)) (fun _ => answer) := by
  have j : Width γ (fun w => Fin (n w)) := hn
  have k : Width γ (fun w => Fin (p w)) := hp
  have a : M γ (fun w => Matrix.of (fun i l => D w (none,i,l))) := by
    intro T ε τ t i l b c
    have y := b.prod c (k.sub t)
    exact hd t _ ((Index.sheet0 ε (fun w => m (τ w))).prod y ((j.prod k).sub t))
  have b : Sheets γ (fun w x => Matrix.of (fun i l => D w (some x,i,l))) := by
    intro T ε τ t x i l e f g
    have y := f.prod g (k.sub t)
    exact hd t _ (e.sheetNo.prod y ((j.prod k).sub t))
  unfold Job.solve
  refine (complete hm hn hp a b hg).bind ?_
  intro T ε τ t x h
  exact writeAnswer (hm.sub t) h

end SymbolicRank.Indexed
