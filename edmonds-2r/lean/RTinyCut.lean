import RTinyNodes
import UTinyNetwork

/-!
# Restricted networks as indexed views

Each lookup has one local address and one ambient address. The
local table also supplies displacement wires, so the translation
never decodes a search tuple inside a matrix multiplication.
-/
set_option autoImplicit false
namespace SymbolicRank.Indexed
open Uniform RankTwo.Interaction

variable {E : Type} {γ : Env E} {I : E → Type} [∀ w, Ix (I w)] [∀ w, DecidableEq (I w)]
    {W : ∀ w, List (I w)} {z : ∀ w, I w → Slot}

def Reads.cutWidth (h : Reads γ (fun w => shortTable (W w).dedup (z w))) :
    @Width E γ (fun w => Subtype (support (W w))) (fun w => Ix.ofList (W w)) := by
  obtain ⟨a,ha⟩ := h
  exact ⟨.apply .size a .arg,fun i => congrArg Word.num (ha i).1⟩

def Reads.cutEntry (h : Reads γ (fun w => shortTable (W w).dedup (z w)))
    {a : ∀ w, Subtype (support (W w))}
    (ha : @Index E γ (fun w => Subtype (support (W w))) (fun w => Ix.ofList (W w)) a) :
    Reads γ (fun w => both (idx (a w).val) (wire (z w (a w).val))) := by
  have k : Num γ (fun w => (W w).dedup.idxOf (a w).val) := ha
  have len : Num γ (fun w => (W w).dedup.length) := h.cutWidth
  refine h.lookup (len.minus k.succ) ?_
  intro w d ok
  have lt : (W w).dedup.idxOf (a w).val < (W w).dedup.length :=
    List.idxOf_lt_length_iff.mpr (List.mem_dedup.mpr (a w).property)
  simpa only [List.getElem_idxOf lt] using ok.2 _ lt

def Reads.cutShift (h : Reads γ (fun w => shortTable (W w).dedup (z w))) :
    letI : ∀ w, Ix (Subtype (support (W w))) := fun w => Ix.ofList (W w)
    V γ (fun w (i : Subtype (support (W w))) => z w i.val) := by
  intro D δ σ s a ha
  exact ((h.sub s).cutEntry ha).right

def N.cut {r : ∀ w, Network (I w)} (hr : N γ r)
    (h : Reads γ (fun w => shortTable (W w).dedup (z w))) :
    letI : ∀ w, Ix (Subtype (support (W w))) := fun w => Ix.ofList (W w)
    N γ (fun w => (r w).cut (support (W w))) := by
  letI : ∀ w, Ix (Subtype (support (W w))) := fun w => Ix.ofList (W w)
  refine ⟨?_,?_,?_⟩
  · intro D δ σ s a b ha hb
    have i := ((h.sub s).cutEntry (ha.fst Width.bool)).left
    have j := ((h.sub s).cutEntry (hb.fst Width.bool)).left
    exact hr.coeff s _ _ (Index.prod i (ha.snd Width.bool) Width.bool)
      (Index.prod j (hb.snd Width.bool) Width.bool)
  · intro D δ σ s a ha
    have i := ((h.sub s).cutEntry (ha.fst Width.bool)).left
    exact hr.out s _ (Index.prod i (ha.snd Width.bool) Width.bool)
  · intro D δ σ s a ha
    have i := ((h.sub s).cutEntry (ha.fst Width.bool)).left
    exact hr.inp s _ (Index.prod i (ha.snd Width.bool) Width.bool)

end SymbolicRank.Indexed
