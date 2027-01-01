import RUnpack
import RShortTrial
import RFacEntry
import UShort

/-!
# First-order coordinate compression

The initial state carries the original point and implicit zero labels.
Each replacement tabulates an array of label–address pairs. One Boolean
tag tells a reader which of these formats is present. In particular,
the empty variable domain needs no separate initialization loop.

The provisional certificate consists of the rank, two pivot arrays and
the tagged source of the labels. The caller materializes those labels
when it writes the final certificate.
-/

set_option autoImplicit false
namespace SymbolicRank.Indexed
open Uniform

/-- A false tag denotes an address array with implicit label zero. -/
def shortPoint {I : Type} [Ix I] : Image (I → Fin 3 × Slot) :=
  fun x d => if d.fst.bool then vec (pair idx wire) x d.snd
    else (∀ i, (x i).1 = 0) ∧ vec wire (fun i => (x i).2) d.snd

def labelSource {I : Type} [Ix I] : Image (I → Fin 3) :=
  fun labels d => ∃ w : I → Fin 3 × Slot, shortPoint w d ∧ ∀ i, (w i).1 = labels i

abbrev certRep {I J K : Type} [Ix I] [Ix J] [Ix K] : Image (Certificate I J K) :=
  fun c => both (number c.rank) (both (vec idx c.rows) (both (vec idx c.cols) (labelSource c.labels)))

variable {E : Type} {γ : Env E} {I J K : E → Type}
    [∀ w, Ix (I w)] [∀ w, Ix (J w)] [∀ w, Ix (K w)]
    {x : ∀ w, I w → Slot} {v : ∀ w, I w → Fin 3 × Slot}
    {c : ∀ w, Certificate (I w) (J w) (K w)}

def Reads.initialShort (h : Reads γ (fun w => Indexed.vec wire (x w))) :
    Reads γ (fun w => shortPoint (fun i => (0,x w i))) := by
  refine ((Bit.const false).join h).weaken ?_
  intro w d hd
  have tag : d.fst = Word.flag false := hd.1
  rw [shortPoint,tag,Word.bool_flag,if_neg (by decide)]
  exact ⟨fun _ => rfl,hd.2⟩

def Reads.storedShort (h : Reads γ (fun w => Indexed.vec (Indexed.pair idx wire) (v w))) :
    Reads γ (fun w => shortPoint (v w)) := by
  refine ((Bit.const true).join h).weaken ?_
  intro w d hd
  have tag : d.fst = Word.flag true := hd.1
  rw [shortPoint,tag,Word.bool_flag,if_pos rfl]
  exact hd.2

def Reads.shortView (h : Reads γ (fun w => shortPoint (v w))) :
    VRead γ (fun _ => Indexed.pair idx wire) v := by
  intro D δ σ s i hi
  obtain ⟨t,ht⟩ := h.sub s
  obtain ⟨a,ha⟩ := hi
  let cell := Term.apply .get (.apply .snd t .arg) a
  refine ⟨.select (.apply .fst t .arg) cell (.apply .pair (.lit 0) cell),fun w => ?_⟩
  have eq : cell.eval (δ w) = (t.eval (δ w)).snd.atIdx (Ix.equiv (i w)).val := by
    rw [show cell = Term.apply .get (.apply .snd t .arg) a from rfl,Term.eval,
      show a.eval (δ w) = Word.num (Ix.equiv (i w)).val from ha w]
    rfl
  change Indexed.pair idx wire (v (σ w) (i w))
    (if (t.eval (δ w)).fst.bool then cell.eval (δ w)
      else Word.pair (.num 0) (cell.eval (δ w)))
  rw [eq]
  have rep := ht w
  dsimp only [shortPoint] at rep
  split
  · rename_i usePair
    rw [if_pos usePair] at rep
    exact rep (i w)
  · rename_i useSlot
    rw [if_neg useSlot] at rep
    refine ⟨?_,rep.2 (i w)⟩
    change Word.num 0 = Word.num (v (σ w) (i w)).1.val
    rw [rep.1]
    rfl

def Reads.shortWires (h : Reads γ (fun w => shortPoint (v w))) :
    V γ (fun w i => (v w i).2) :=
  fun {_ _ _} s i hi => (h.shortView s i hi).right

def Reads.labelSource (h : Reads γ (fun w => shortPoint (v w))) :
    Reads γ (fun w => Indexed.labelSource (fun i => (v w i).1)) :=
  h.weaken (fun w _ a => ⟨v w,a,fun _ => rfl⟩)

def Reads.certRank (h : Reads γ (fun w => certRep (c w))) :
    Num γ (fun w => (c w).rank) := h.left

def Reads.certRows (h : Reads γ (fun w => certRep (c w))) :
    Reads γ (fun w => Indexed.vec idx (c w).rows) := h.right.left

def Reads.certCols (h : Reads γ (fun w => certRep (c w))) :
    Reads γ (fun w => Indexed.vec idx (c w).cols) := h.right.right.left

def Reads.certLabels (h : Reads γ (fun w => certRep (c w))) :
    VRead γ (fun _ => idx) (fun w => (c w).labels) := by
  intro D δ σ s i hi
  refine Reads.unpack (X := fun w => I (σ w) → Fin 3 × Slot) (R := fun _ => shortPoint)
    (Q := fun w a => ∀ j, (a j).1 = (c (σ w)).labels j) (h.right.right.right.sub s) ?_
  intro T ε τ t a view eq
  refine (view.shortView.get (hi.sub t)).left.weaken ?_
  intro w d label
  change idx ((c (σ (τ w))).labels (i (τ w))) d
  rw [← eq]
  exact label

private structure ShortState (I : Type) [Ix I] (k : ℕ) where
  pos : ℕ
  valid : pos + k ≤ Ix.size I
  point : I → Fin 3 × Slot

namespace Makes

def copyPoint (hi : Width γ I) (hv : VRead γ (fun _ => pair idx wire) v) :
    Makes γ (fun w => Job.copyPoint (v w)) (fun _ => vec (pair idx wire)) := by
  unfold Job.copyPoint
  exact tab hi (fun s i h => Makes.pure (hv s i h))

private def evaluating : ShortEval := @Makes.eval

variable [∀ w, DecidableEq (I w)] [∀ w, DecidableEq (J w)] [∀ w, DecidableEq (K w)]
    {A : ∀ w, Matrix (J w) (K w) Slot} {B : ∀ w, I w → Matrix (J w) (K w) Slot}
    {g : E → Fin 3 → Slot} {rank : E → ℕ}

/-- Compress each coordinate, carrying the current position and the tagged point. -/
def shortCoords (hi : Width γ I) (hj : Width γ J) (hk : Width γ K)
    (ha : M γ A) (hb : Sheets γ B) (hx : Reads γ (fun w => vec wire (x w)))
    (hg : V γ g) (hr : Num γ rank) :
    Makes γ (fun w => Job.shortCoords (A w) (B w) (x w) (g w) (rank w) (Ix.size (I w)) le_rfl)
      (fun _ => shortPoint) := by
  refine Makes.loop (Y := fun w k => ShortState (I w) k)
    (fun w k a => Job.shortForward (A w) (B w) (g w) (rank w) k a.pos a.valid a.point)
    (fun _ _ a => both (number a.pos) (shortPoint a.point)) hi
    (fun w => ⟨0,by omega,fun i => (0,x w i)⟩) ((Num.lit 0).join hx.initialShort) ?_ ?_
  · intro D δ σ s a h
    simp only [Job.shortForward]
    exact Makes.pure h.right
  · intro D δ σ s k _ a h
    simp only [Job.shortForward]
    refine Begin.start ?_
    have pos : Num δ (fun w => (a w).pos) := h.left
    have point : Reads δ (fun w => shortPoint (a w).point) := h.right
    let j : ∀ w, Fin (Ix.size (I (σ w))) :=
      fun w => ⟨(a w).pos,by have := (a w).valid; omega⟩
    let u : ∀ w, I (σ w) := fun w => Ix.equiv.symm (j w)
    have hu : Index δ u := Index.ofAddress (fun w => I (σ w)) j pos
    refine Part.bind (coordinate evaluating (hi.sub s) (hj.sub s) (hk.sub s)
      (ha.sub s) (hb.sub s) point.shortWires (hg.sub s) (hr.sub s) hu) ?_
    intro Z ζ ρ t l hl
    have gl := hg (s.trans t) l hl
    have updated := (point.shortView.sub t).atUpdate
      (y := fun w => (l w,g (σ (ρ w)) (l w))) (hu.sub t) (hl.join gl)
    refine Part.bind (copyPoint (hi.sub (s.trans t)) updated) ?_
    intro U η τ p w hw
    refine Part.resume (fun i => ⟨(a (ρ (τ i))).pos+1,by have := (a (ρ (τ i))).valid; omega,w i⟩)
       ((pos.sub (t.trans p)).succ.join hw.storedShort) ?_
    exact fun _ => rfl

/-- Final elimination supplies the rank and the two arrays of pivot indices. -/
def shorten (hi : Width γ I) (hj : Width γ J) (hk : Width γ K)
    (ha : M γ A) (hb : Sheets γ B) (hx : Reads γ (fun w => vec wire (x w)))
    (hg : V γ g) (hr : Num γ rank) :
    Makes γ (fun w => Job.shorten (A w) (B w) (x w) (g w) (rank w))
      (fun _ => certRep) := by
  unfold Job.shorten
  refine (shortCoords hi hj hk ha hb hx hg hr).bind ?_
  intro D δ σ s w hw
  refine (shortTest evaluating (hi.sub s) (hj.sub s) (hk.sub s)
    (ha.sub s) (hb.sub s) hw.shortWires).bind ?_
  intro Z ζ ρ t e he
  exact Makes.pure (he.left.join (he.right.left.join (he.right.right.left.join (hw.labelSource.sub t))))

end Makes
end SymbolicRank.Indexed
