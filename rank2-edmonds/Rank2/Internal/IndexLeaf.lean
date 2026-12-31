import Rank2.Internal.LeafContract

/-! A linear scan constructs the mask and densely indexed slots for
one label. Rejected labels only pay for three comparisons. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut
open Frag
open Forest (Tree)

abbrev Source (d m : ℕ) := Both (Prepared d m) (Family m)
abbrev Indexed (d m : ℕ) := Both (Source d m) (Packing.Output m)

variable {K : Type} [Field K] [DecidableEq K] {m d h : ℕ}
    {a : Left m K} {b : Right m K} {C : Mid m K} {T : Tree (Support.all m)}
    {g : Gauge K} {z : Fin d → K} {zero : Fin m}
    {A : Type} [Monoid A] {G : Web (Fin m) A} {p : Priority G}
    {σ f l : Fin m → Fin m} {t : Prepared d m K}

def source (t : Prepared d m K) (p : Priority G) (σ f l : Fin m → Fin m) :
    Source d m K := (t,((σ,p.parent),f),l)

def order (d m : ℕ) : Code (Source d m) (Track m) := .seq (.seq (.seq .snd .fst) .fst) .fst
def parent (d m : ℕ) : Code (Source d m) (Track m) := .seq (.seq (.seq .snd .fst) .fst) .snd
def owner (d m : ℕ) : Code (Source d m) (Track m) := .seq (.seq .snd .fst) .snd
def label (d m : ℕ) : Code (Source d m) (Track m) := .seq .snd .snd

def same {D : Wire} (i j : SelectV D m) := Code.seq (.pair i j) (Bridge.Scene.same m)

def select (d : ℕ) (zero x : Fin m) : Code (Source d m) Flag :=
  both (same ((label d m).atIdx x) (.addr x))
    (both (.flag (decide (x ≠ zero))) (opposite (same ((owner d m).atIdx x) (.addr zero))))

def members (d : ℕ) (x : Fin m) : Code (Source d m) (Mask m) :=
  let i := (owner d m).atIdx x
  let j := (parent d m).read i
  .tab (fun y => either (same (.addr y) j)
    (either (same (.addr y) i) (same ((label d m).atIdx y) (.addr x))))

def index (d : ℕ) (x : Fin m) : Code (Source d m) (Packing.Output m) :=
  .seq (.pair (order d m) (members d x)) (Packing.pack m m le_rfl)

theorem read_family (g : Gauge K) (t : Prepared d m K) (p : Priority G)
    (σ f l : Fin m → Fin m) :
    Cost g (order d m) (source t p σ f l) σ 0 0 ∧
    Cost g (parent d m) (source t p σ f l) p.parent 0 0 ∧
    Cost g (owner d m) (source t p σ f l) f 0 0 ∧
    Cost g (label d m) (source t p σ f l) l 0 0 := by
  have h := Peek.snd (A := Prepared d m) (B := Family m) g t (((σ,p.parent),f),l)
  exact ⟨h.left.left.left.cost (low_track g σ),h.left.left.right.cost (low_track g p.parent),
    h.left.right.cost (low_track g f),h.right.cost (low_track g l)⟩

theorem select_ok (g : Gauge K) (t : Prepared d m K) (p : Priority G)
    (σ f l : Fin m → Fin m) (x : Fin m) :
    Tests g (select d p.root x) (source t p σ f l) (selected p.root f l x) 37 12 := by
  obtain ⟨_,_,hf,hl⟩ := read_family g t p σ f l
  have hpos (y : Fin m) := Cost.addr g (A := Source d m) (source t p σ f l) y
  have he := Tests.make
    (Cost.flag g (A := Source d m) (source t p σ f l) (decide (x ≠ p.root)))
    (decide_eq_true_iff (p := x ≠ p.root))
  exact (Tests.equal (hl.get x) (hpos x)).both
    (he.both (Tests.equal (hf.get x) (hpos p.root)).opposite)

theorem members_ok (g : Gauge K) (t : Prepared d m K) (p : Priority G)
    (σ f l : Fin m → Fin m) (x : Fin m) :
    Cost g (members d x) (source t p σ f l) (included (leaf p.parent f l x)) (m*52) 12 := by
  obtain ⟨_,hp,hf,hl⟩ := read_family g t p σ f l
  have hpos (y : Fin m) := Cost.addr g (A := Source d m) (source t p σ f l) y
  have hi := hf.get x
  have hj := hp.read hi
  exact tab_mask (w := 50) (fun y =>
    (Tests.equal (hpos y) hj).either ((Tests.equal (hpos y) hi).either
      (Tests.equal (hl.get y) (hpos x))))

theorem index_ok (g : Gauge K) (t : Prepared d m K) (hs : Ordered p σ)
    (f l : Fin m → Fin m) (x : Fin m) :
    ∃ u, Packed (leaf p.parent f l x) u ∧
      Cost g (index d x) (source t p σ f l) ((leaf p.parent f l x).ncard,u) (1+66*m) 12 := by
  have hr := (read_family g t p σ f l).1
  have hm := members_ok g t p σ f l x
  obtain ⟨u,hu,ht⟩ := Packing.sorted g hs (leaf p.parent f l x)
  exact ⟨u,hu.packed,((hr.pair hm).seq ht).weaken (by omega) le_rfl⟩

end Rank2.Internal.Cut

