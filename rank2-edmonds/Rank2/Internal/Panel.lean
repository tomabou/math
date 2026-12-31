import Rank2.Internal.Scout

/-! The dense panel used both before and after the growth loop. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star.Panel
open Cut Frag

abbrev Data (d m : ℕ) := Both (Point d) (Both (Mask m) (Both (AddrV m) (TableW m)))

variable {m d w h b w' : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {D : Wire} {X : D K} {W : Cells m K} {V : Set (Fin m)} {z : Fin d → K}
    {P : Code D (Data d m)} {i j p q v : Fin m} {u : Bool}

def data (z : Fin d → K) (V : Set (Fin m)) (v : Fin m) (W : Cells m K) :
    Data d m K := (z,included V,v,W)

structure View (g : Gauge K) (b h : ℕ) (P : Code D (Data d m)) (X : D K)
    (z : Fin d → K) (V : Set (Fin m)) (v : Fin m) (W : Cells m K) : Prop where
  peek : Peek g P X (data z V v W)
  alphabet : Stage.Alphabet g b z
  low : Low g h (TableW m) W

def mask (P : Code D (Data d m)) := (P.seq .snd).seq .fst
def anchor (P : Code D (Data d m)) := ((P.seq .snd).seq .snd).seq .fst
def reader (P : Code D (Data d m)) := Reads.dense (((P.seq .snd).seq .snd).seq .snd)
def there (P : Code D (Data d m)) (i : Fin m) := (mask P).atIdx i
def color (P : Code D (Data d m)) (u : Bool) (i j : Fin m) :=
  Reads.check (reader P) (.inl u) (.addr i) (.addr j) (.addr i) (.addr j)
def member (P : Code D (Data d m)) (u : Bool) (i : Fin m) :=
  both (there P i) (Reads.check (reader P) (.inl u) (anchor P) (.addr i) (anchor P) (.addr i))

def fee := Reads.time 34
def time := 5*fee+100
def peak (h : ℕ) := max 12 (Reads.high h)

def Bad (W : Cells m K) (V : Set (Fin m)) (i j : Fin m) :=
  i ∈ V ∧ j ∈ V ∧ (Color W true i i ∨ ¬Proper (W i j) (W j i))

def bad (P : Code D (Data d m)) (i j : Fin m) :=
  both (there P i) (both (there P j) (either (color P true i i)
    (opposite (Reads.check (reader P) (.inr 1) (.addr i) (.addr j) (.addr i) (.addr j)))))

omit [DecidableEq K] in
theorem sound (h : ∀ i j, ¬Bad W V i j) : Sound W V where
  proper := fun i hi j hj => by by_contra hn; exact h i j ⟨hi,hj,.inr hn⟩
  scalar := fun i hi => (no_red (fun e => h i i ⟨hi,hi,.inl e⟩)).1

omit [DecidableEq K] in
theorem Bad.broken {A C : Mid m K} {ρ : Fin m → K} {k : Fin m}
    (hm : Many K) (hl : AllLive A k) (h : Bad (face A k) (leaves k) i j) :
    Broken A C ρ k ![i,j,i,j] := by
  obtain ⟨hi,hj,hc|hp⟩ := h
  · exact Star.broken hi hj hi hj
      (fun _ hi' _ _ _ hs => hc.ne (hs.align hm hi' (hl i hi)).scalar rfl)
  · exact broken_pair hm hl hi hj hp

namespace View

variable (hv : View g b h P X z V v W)
include hv

theorem grid : Cost g (P.seq .fst) X z 0 b := hv.peek.left.cost (h := b) hv.alphabet.2

theorem mask_ok : Cost g (mask P) X (included V) 0 0 :=
  hv.peek.right.left.cost (low_mask g V)

theorem anchor_ok : At g (anchor P) X v :=
  (hv.peek.right.right.left.cost (h := 0) trivial).weaken (by decide) le_rfl

theorem reads : Reads g (reader P) X W 34 h :=
  Reads.dense_ok (hv.peek.right.right.right.cost hv.low)

theorem at_ok (i : Fin m) : Tests g (there P i) X (i ∈ V) 2 0 := at_mask hv.mask_ok i

theorem color_ok (u : Bool) (i j : Fin m) :
    Tests g (color P u i j) X (Color W u i j) fee (Reads.high h) :=
  Reads.color hv.reads (at_const ..) (at_const ..) u

theorem member_ok (u : Bool) (i : Fin m) :
    Tests g (member P u i) X (i ∈ side W V v u) (fee+4) (Reads.high h) :=
  ((hv.at_ok i).both (Reads.color hv.reads hv.anchor_ok (at_const ..) u)).weaken
    (by unfold fee; omega) (by simp)

theorem bad_ok (i j : Fin m) : Tests g (bad P i j) X (Bad W V i j) time (peak h) :=
  ((hv.at_ok i).both ((hv.at_ok j).both ((hv.color_ok true i i).either
    (Reads.proper hv.reads (at_const ..) (at_const ..)).opposite))).weaken
    (by unfold time fee; omega) (by unfold peak; omega)

end View
end Rank2.Internal.Star.Panel
