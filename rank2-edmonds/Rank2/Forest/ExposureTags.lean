import Rank2.Forest.ExposureWindow

/-! Transfer a retained family of scalar slots back to
a normalized pivot test by checking only its own sites. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose.Play
open Internal Internal.Cut
open Rank2.Prime (Edge H)
open scoped Classical

variable {m i j n d f : ℕ} {K : Type} [Field K]
    {x y u v r t k l w : Fin m} {W Z : Cells m K}
    {X Y : Set (Fin m)}

open Pencil Transfer
open Internal.Bridge (spike)
open Internal.Bundle (subL subB subR)
variable {G : Roads m} {a a₀ : Left m K} {b b₀ : Right m K} {C C₀ R : Mid m K}
variable {p : ℕ} {M N D : Surface m K} {ι : Fin n → Fin m} {κ : Fin p → Fin n}
    {q : Fin n} {s : K} {σ : Fin 6 → Fin m} {S : Schedule m}

def indexSlot (ι : Fin n → Fin m) : Slot n → Slot m
  | .unit => .unit
  | .left i p => .left (ι i) p
  | .right i p => .right (ι i) p
  | .edge i j => .edge (ι i) (ι j)
  | .mark i j p q => .mark (ι i) (ι j) p q
  | .pivot i j => .pivot (ι i) (ι j)
  | .fault x r u t p q => .fault (ι x) (ι r) (ι u) (ι t) p q
  | .enter x r u t p => .enter (ι x) (ι r) (ι u) (ι t) p
  | .leave x r u t p => .leave (ι x) (ι r) (ι u) (ι t) p
  | .minor x r u t => .minor (ι x) (ι r) (ι u) (ι t)

theorem read_indexSlot (ι : Fin n → Fin m) (s : Slot n) (M : Surface m K) :
    signature M (indexSlot ι s) = signature (window M ι) s := by
  cases s <;> rfl

theorem Retains.window (h : Retains M N) (ι : Fin n → Fin m) :
    Retains (Play.window M ι) (Play.window N ι) := by
  intro s hs
  change signature (Play.window M ι) s ≠ 0 at hs
  change signature (Play.window N ι) s ≠ 0
  rw [←read_indexSlot] at hs ⊢
  exact h (s := indexSlot ι s) hs

theorem Retains.edge (h : Retains M N) (e : Edge (normal M) x y) :
    Edge (normal N) x y :=
  raw_edge _ _ |>.mpr (h (s := .edge x y) ((raw_edge _ _).mp e))

theorem Retains.mark (h : Retains M N) (hm : Base M.lhs M.mid M.rhs)
    (hn : Base N.lhs N.mid N.rhs) (e : defect (normal M) x y ≠ 0) :
    defect (normal N) x y ≠ 0 := by
  obtain ⟨p,q,hp⟩ := (Plain.mark_iff (hm.local_.framed hm.active) hm.local_ x y).mp e
  exact (Plain.mark_iff (hn.local_.framed hn.active) hn.local_ x y).mpr
    ⟨p,q,h (s := .mark x y p q) hp⟩

theorem Retains.arc (h : Retains M N) (hm : Base M.lhs M.mid M.rhs)
    (hn : Base N.lhs N.mid N.rhs) (e : Edge (normal M) x r)
    (hf : ¬FitsCells (normal M) x r u t) :
    ¬FitsCells (normal N) x r u t := by
  intro hh
  have he' := h.edge e
  obtain ⟨p,q⟩ := (fits_iff hn.local_ hn.active he').mp hh
  have hr := (system hm.local_ hm.active).symm e
  exact hf ((fits_iff hm.local_ hm.active e).mpr
    ⟨Keeps.reflected h (pivot hm.local_ hm.active e) p,
      Keeps.reflected h (pivot hm.local_ hm.active hr) q⟩)

theorem Retains.tag (h : Retains M N) (hm : Base M.lhs M.mid M.rhs)
    (hn : Base N.lhs N.mid N.rhs) (p : Tag m)
    (he : Tag.trueAt (normal M) p) : Tag.trueAt (normal N) p := by
  cases p with
  | edge => exact h.edge he
  | large => exact h.mark hm hn he
  | arc => exact ⟨h.edge he.1,h.arc hm hn he.1 he.2⟩

def Tag.view : Tag m → Fin 6 → Fin m
  | .edge x y | .large x y => Quad x y y y
  | .arc x r u t => Quad x r u t

def Tag.small : Tag m → Tag 6
  | .edge .. => .edge 0 1
  | .large .. => .large 0 1
  | .arc .. => .arc 0 1 2 3

theorem Tag.natural (p : Tag m) (M : Surface m K) :
    Tag.trueAt (normal M) p ↔ Tag.trueAt (normal (window M p.view)) p.small := by
  cases p <;> rfl

def KeepsOn (S : Schedule m) (M N : Surface m K) :=
  ∀ p ∈ S, Retains (window M p.view) (window N p.view)

def Tested (S : Schedule m) (M : Surface m K) :=
  ∀ p ∈ S, Tiny (window M p.view)

theorem KeepsOn.saved (h : KeepsOn S M N) (hm : Live M) (hn : Live N)
    (ht : Tested S M) (hu : Tested S N) : Saved S (normal M) (normal N) :=
  fun p hp e => (p.natural N).mpr ((h p hp).tag ⟨ht p hp,hm.window _⟩
    ⟨hu p hp,hn.window _⟩ _ ((p.natural M).mp e))

theorem KeepsOn.refl (S : Schedule m) (M : Surface m K) : KeepsOn S M M :=
  fun _ _ => .refl _

theorem KeepsOn.trans (h : KeepsOn S D M) (h' : KeepsOn S M N) : KeepsOn S D N :=
  fun p hp => (h p hp).trans (h' p hp)

end Rank2.Expose.Play

