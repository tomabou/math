import Rank2.Internal.Box

/-! A common reader interface for dense and pending tables.
All addresses are dynamic. A budget of sixteen covers the nested
coordinates in the schedule. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star

abbrev Reader (A : Wire) (m : ℕ) :=
  SiteAddr A m → SiteAddr A m → Code A Box

variable {m w h w' h' : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {A : Wire} {X : A K} {W : Cells m K} {R : Reader A m}
    {i j p q : Fin m} {a b c d : SiteAddr A m}

def At (g : Gauge K) (a : SiteAddr A m) (X : A K) (i : Fin m) :=
  Cost g a X i 16 0

theorem at_const (g : Gauge K) (X : A K) (i : Fin m) : At g (.addr i) X i :=
  (Cost.addr ..).weaken (by decide) le_rfl

def Reads (g : Gauge K) (R : Reader A m) (X : A K) (W : Cells m K) (w h : ℕ) :=
  ∀ {i j} {a b : SiteAddr A m}, At g a X i → At g b X j → Cost g (R a b) X (W i j) w h

namespace Reads
open Boxes

def dense (p : Code A (TableW m)) : Reader A m :=
  fun i j => (p.read i).read j

theorem dense_ok {p : Code A (TableW m)} (hp : Cost g p X W w h) :
    Reads g (dense p) X W (w+34) h := by
  intro _ _ _ _ ha hb
  exact ((hp.read ha).read hb).weaken (by omega) (by simp)

def pack (R : Reader A m) (a b c d : SiteAddr A m) : Code A Pack :=
  .pair (.pair (R a b) (R b a)) (.pair (R c d) (R d c))

theorem pack_ok (hr : Reads g R X W w h)
    (ha : At g a X i) (hb : At g b X j) (hc : At g c X p) (hd : At g d X q) :
    Cost g (pack R a b c d) X (Boxes.row W i j p q) (w+w+(w+w)) h :=
  (((hr ha hb).pair (hr hb ha)).pair ((hr hc hd).pair (hr hd hc))).weaken
    le_rfl (by simp)

def normalize (R : Reader A m) (k : SiteAddr A m) : Reader A m :=
  fun a b => .seq (.pair (.pair (R a k) (R a b)) (.pair (R k b) (R k b))) Boxes.norm

def normW (w : ℕ) := w+w+(w+w)+cap Boxes.norm
def normH (h : ℕ) := max h (cap Boxes.norm*(h+1))

theorem norm_ok {M : Mid m K} (hr : Reads g R X (block M) w h) (hc : At g c X p) :
    Reads g (normalize R c) X (face M p) (normW w) (normH h) := by
  intro _ _ _ _ ha hb
  have he := ((((hr ha hc).pair (hr ha hb)).pair ((hr hc hb).pair (hr hc hb))).weaken
    le_rfl (show max (max h h) (max h h) ≤ h by simp)).fixed Boxes.norm
  rw [Boxes.norm_eq] at he
  exact he

abbrev Kind := Bool ⊕ Fin 6

def inspect : Kind → Code Pack Flag
  | .inl u => color u
  | .inr 0 => aligned
  | .inr 1 => proper
  | .inr 2 => same
  | .inr 3 => twins
  | .inr 4 => orbit
  | .inr _ => spectrum

def fee := Finset.univ.sup fun e => cap (inspect e)
def time (w : ℕ) := w+w+(w+w)+fee
def high (h : ℕ) := max h (fee*(h+1))

def check (R : Reader A m) (e : Kind) (a b c d : SiteAddr A m) :=
  (pack R a b c d).seq (inspect e)

theorem check_ok {P : Prop} (hr : Reads g R X W w h)
    (ha : At g a X i) (hb : At g b X j) (hc : At g c X p) (hd : At g d X q)
    (e : Kind) (ht : val (inspect e) (Boxes.row W i j p q) = true ↔ P) :
    Tests g (check R e a b c d) X P (time w) (high h) := by
  have hf : cap (inspect e) ≤ fee :=
    Finset.le_sup (f := fun e => cap (inspect e)) (Finset.mem_univ e)
  exact (Tests.make ((hr.pack_ok ha hb hc hd).fixed (inspect e)) ht).weaken
    (Nat.add_le_add_left hf _) (max_le_max le_rfl (Nat.mul_le_mul_right _ hf))

theorem aligned {M : Mid m K} (hr : Reads g R X (block M) w h)
    (ha : At g a X i) (hb : At g b X j) (hi : Live M j i) :
    Tests g (check R (.inr 0) a b a a) X (Aligned M j i) (time w) (high h) :=
  hr.check_ok ha hb ha ha (.inr 0) (aligned_eq M j i hi)

theorem proper (hr : Reads g R X W w h) (ha : At g a X i) (hb : At g b X j) :
    Tests g (check R (.inr 1) a b a b) X (Proper (W i j) (W j i)) (time w) (high h) :=
  hr.check_ok ha hb ha hb (.inr 1) (proper_eq ..)

theorem color (hr : Reads g R X W w h) (ha : At g a X i) (hb : At g b X j) (u : Bool) :
    Tests g (check R (.inl u) a b a b) X (Color W u i j) (time w) (high h) :=
  hr.check_ok ha hb ha hb (.inl u) (color_eq ..)

theorem same (hr : Reads g R X W w h)
    (ha : At g a X i) (hb : At g b X j) (hc : At g c X p) (hd : At g d X q) :
    Tests g (check R (.inr 2) a b c d) X (W i j = W p q) (time w) (high h) :=
  hr.check_ok ha hb hc hd (.inr 2) (same_eq ..)

theorem twins (hr : Reads g R X W w h) (ha : At g a X i) (hb : At g b X j)
    (hc : At g c X p) :
    Tests g (check R (.inr 3) a c b c) X (Identical W i j p) (time w) (high h) :=
  hr.check_ok ha hc hb hc (.inr 3) (twins_eq ..)

theorem orbit (hr : Reads g R X W w h)
    (ha : At g a X i) (hb : At g b X j) (hc : At g c X p) (hd : At g d X q) :
    Tests g (check R (.inr 4) a b c d) X (Orbit W i j p q) (time w) (high h) :=
  hr.check_ok ha hb hc hd (.inr 4) (orbit_eq ..)

theorem spectrum (hr : Reads g R X W w h)
    (ha : At g a X i) (hb : At g b X j) (hc : At g c X p) (hd : At g d X q) :
    Tests g (check R (.inr 5) a b c d) X (Spec W i j p q) (time w) (high h) :=
  hr.check_ok ha hb hc hd (.inr 5) (spectrum_eq ..)

end Reads
end Rank2.Internal.Star
