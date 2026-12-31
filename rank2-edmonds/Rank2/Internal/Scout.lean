import Rank2.Internal.Expand
import Rank2.Internal.TriangleCost

/-! Building a three-relation query, with optional inequality on
one scalar component. All three Boolean matrices and both arrays
of labels are materialized from charged elementary expressions. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star.Scout
open Cut BoolMM

abbrev Test2 (D : Wire) (m : ℕ) := Fin m → Fin m → Code D Flag
abbrev Label (D : Wire) (m : ℕ) := Fin m → Fin m → Code D Scalar

variable {m d w h w' h' b : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {D : Wire} {X : D K} {p q r : Test2 D m} {E F G : Relation m} {T : Test m}
    {a e : Label D m} {U V : Values m K} {P : Polynomial ℕ}
    {L : Library d m} {Z : Code D (Point d)} {z : Fin d → K}

def Rules (g : Gauge K) (p : Test2 D m) (X : D K) (E : Relation m) (w h : ℕ) :=
  ∀ i j, Tests g (p i j) X (E i j) w h

def Charges (g : Gauge K) (a : Label D m) (X : D K) (U : Values m K) (w h : ℕ) :=
  ∀ i j, Cost g (a i j) X (U i j) w h

def table (p : Test2 D m) : Code D (Edges m) := .tab fun i => .tab (p i)
def three (p q r : Test2 D m) := Code.pair (.pair (table p) (table q)) (table r)
def tableW (m w : ℕ) := m*(m*(w+2)+2)
def threeW (m w : ℕ) := tableW m w + tableW m w + tableW m w

theorem Rules.table (hp : Rules g p X E w h) :
    Cost g (Scout.table p) X (Scc.bits E) (tableW m w) h := by
  have he := Cost.table (I := Fin m) (B := Mask m) (p := fun i => Code.tab (p i))
    (v := Scc.bits E) (fun i => tab_mask (S := {j | E i j}) (hp i))
  rw [Fintype.card_fin] at he; exact he

theorem Rules.three (hp : Rules g p X E w h) (hq : Rules g q X F w h)
    (hr : Rules g r X G w h) :
    Cost g (Scout.three p q r) X (input E F G) (threeW m w) h :=
  ((hp.table.pair hq.table).pair hr.table).weaken le_rfl (by simp)

def seek (o : Fin m) (L : Library d m) (p q r : Test2 D m) :=
  (three p q r).seq (BoolMM.find o L.multiply)

def seekW (m w w' : ℕ) := threeW m w + (w'+chooseW m)

theorem seek_ok (o : Fin m) (hl : BoolMM.Correct L w' P) (hp : Rules g p X E w h)
    (hq : Rules g q X F w h) (hr : Rules g r X G w h)
    (ht : ∀ i t j, T i t j ↔ targets E F G i t j) :
    Yields g (seek o L p q r) X (Found T) (seekW m w w') h := by
  have he : T = targets E F G := by ext; exact ht ..
  rw [he]
  exact (Yields.seq (hp.three hq hr) (find_ok hl.bool g o E F G)).weaken le_rfl (by simp)

def atSlot (a e : Label D m) (s : Bool × Fin m × Fin m) :=
  if s.1 then e s.2.1 s.2.2 else a s.2.1 s.2.2

def labels (a e : Label D m) : Code D (Point (tally m)) :=
  .tab fun i => atSlot a e ((BoolMM.slot m).symm i)

theorem labels_ok (ha : Charges g a X U w h) (he : Charges g e X V w h) :
    Cost g (labels a e) X (BoolMM.vector U V) (tally m*(w+2)) h := by
  have h₁ (s : Bool × Fin m × Fin m) : Cost g (atSlot a e s) X (values U V s) w h := by
    rw [atSlot,values]
    split
    · apply he
    · apply ha
  have hc := Cost.table (I := Fin (tally m)) (B := Scalar)
    (p := fun i => atSlot a e ((BoolMM.slot m).symm i))
    (v := BoolMM.vector U V) (fun i => h₁ _)
  rw [Fintype.card_fin] at hc; exact hc

def probe (o : Fin m) (L : Library d m) (p q r : Test2 D m)
    (Z : Code D (Point d)) (a e : Label D m) :=
  (Code.pair (three p q r) (.pair Z (labels a e))).seq (L.probe o)

def probeW (m w w' : ℕ) := threeW m w + tally m*(w+2)+w'
def probeH (m b h : ℕ) (P : Polynomial ℕ) :=
  max (max h (max b h)) (P.eval (b+tally m+h))

theorem probe_ok (o : Fin m) (hl : BoolMM.Correct L w' P) (hp : Rules g p X E w h)
    (hq : Rules g q X F w h) (hr : Rules g r X G w h)
    (hz : Cost g Z X z 0 b) (hg : Stage.Alphabet g b z)
    (ha : Charges g a X U w h) (he : Charges g e X V w h)
    (ht : ∀ i t j, T i t j ↔ mismatch E F G U V i t j) :
    Yields g (probe o L p q r Z a e) X (Found T) (probeW m w w') (probeH m b h P) := by
  have hm : T = mismatch E F G U V := by ext; exact ht ..
  rw [hm]
  have hv := labels_ok ha he
  have hv' := hl.labelled K g b h z o E F G U V hg hv.low
  exact (Yields.seq ((hp.three hq hr).pair (hz.pair hv)) hv').weaken
    (by unfold probeW; omega) le_rfl

end Rank2.Internal.Star.Scout
