import Rank2.Forest.SweepCode
import Rank2.Forest.AddProbe

/-!
# Program for refreshing both common columns
A panel is already materialized. Matrix entries in the core and
the old image can still carry a lazy access cost.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Code Run Fast Polynomial

variable {m p n d w h c u t : ℕ} {K : Type} [Field K] [DecidableEq K]
    {A B D : Wire} {x : A K} {g : Gauge K}

theorem before_meets {F : Code A B} {v : B K}
    (hf : Meets (F.run (height g) x) v 0 h) (y : D K) :
    Meets ((Code.seq (.fst (B := D)) F).run (height g) (x,y)) v 0 h :=
  (seq_meets (p := .fst (B := D)) (x := (x,y)) (w := 0) (b := 0)
    ⟨rfl,le_rfl,le_rfl⟩ hf).weaken le_rfl (max_le (Nat.zero_le h) le_rfl)

namespace Expansion

variable {Y : Memory m p} {L : Expansion m p} {e : Fin n → Fin p}
    {C : Mid m K} {R : EntryTable m p K} {v : Probe p K}
    {r : Code A (Mat (Line m) (Fin n))} {V : Code A (Mat (Fin p) Unit)}
    {b : Bank A (Line m) Unit} {f : Bank A (Line m) (Line m)}
    {Z : Code A (Point d)} {z : Fin d → K}
    {q : Avoid d (m*4) 2} {P Q : ℕ[X]}
    {s : Separate d (m*2) n}

def align (Y : Memory m p) (Z : Code A (Point d))
    (r : Code A (Mat (Line m) (Fin n))) (b : Bank A (Line m) Unit)
    (f : Bank A (Line m) (Line m)) (q : Avoid d (m*4) 2) :
    Code (Both A (Point n)) Scalar :=
  Activation.move Y.cover.parent (.seq .fst Z) (Bank.pull .fst f) (Bank.pull .fst b)
    (images (.seq .fst r) .snd) q

def refresh (Y : Memory m p) (Z : Code A (Point d)) (e : Fin n → Fin p)
    (r : Code A (Mat (Line m) (Fin n))) (V : Code A (Mat (Fin p) Unit))
    (b : Bank A (Line m) Unit) (f : Bank A (Line m) (Line m))
    (s : Separate d (m*2) n) (q : Avoid d (m*4) 2) : Code A (Columns m p) :=
  .keep (separate Z r s) <| .keep (align Y Z r b f q)
    (columns e (.seq .fst (.seq .fst r)) (.seq .fst (.seq .fst V))
      (Bank.pull .fst (Bank.pull .fst b)) (.seq .fst .snd) .snd)

def freshW (m p n w u t : ℕ) :=
  (0+m*2*(0+4)+u) + (Activation.moveW m (max w (n*8+1)) t + additionW m p n w)

def freshH (P Q : ℕ[X]) (m n c h : ℕ) :=
  max (max (max c h) (Q.eval (c+m*2+n+h)))
    (max (Activation.moveH P m c (max h (mulH n c h))) (additionH n c h))

theorem refreshed (hq : Avoids q t P) (hs : Separates s u Q)
    (hz : Stage.Alphabet g c z) (hZ : Meets (Z.run (height g) x) z 0 c)
    (hy : Y.Compatible C R v) (hv : Small g (Y.allowance c) v)
    (hl : Correct R L) (hn : Y.forest.active ≠ L.region)
    (he : Function.Injective e) (hp : Panel Y.forest.active R e)
    (hr : Reads g r x (R.submatrix id e) 0 h) (hr' : Small g h (R.submatrix id e))
    (hV : Reads g V x v 0 h) (hv' : Small g h v)
    (hb : Delivers g b x (R*v) w h) (hf : Delivers g f x C w h) :
    ∃ v' : Probe p K, Meets ((refresh Y Z e r V b f s q).run (height g) x) (v',R*v')
      (freshW m p n w u t) (freshH P Q m n c h) ∧ Renewal Y L g c C R v' := by
  obtain ⟨a,ha,ha',hk⟩ := separate_meets hs hz hZ hr hr'
  have hw : Cost g (.snd (A := A) (B := Point n)) (x,a) a 0 c := Cost.snd x ha'
  have hr₁ : Reads g (.seq (.fst (B := Point n)) r) (x,a) (R.submatrix id e) 0 h :=
    before_meets (D := Point n) hr a
  have him := imaged hr₁ hr' hw
  obtain ⟨y,hy',hbnd,hsw⟩ := Activation.moved Y.cover.parent hq hz
    (before_meets (D := Point n) hZ a)
    ((hf.before (B := Point n) a).weaken (le_max_left w (n*8+1)) (le_max_left h (mulH n c h)))
    ((hb.before (B := Point n) a).weaken (le_max_left ..) (le_max_left ..))
    (him.weaken (le_max_right ..) (le_max_right ..)) (by omega)
  have hy₁ : Gives g (.snd (A := Both A (Point n)) (B := Scalar)) ((x,a),y) y 0 c :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hbnd⟩
  have hw₁ : Cost g (.seq (.fst (B := Scalar)) (.snd (A := A) (B := Point n)))
      ((x,a),y) a 0 c := ⟨before_meets (D := Scalar) hw.run y,ha'⟩
  have hV₁ : Reads g (.seq (.fst (B := Point n)) V) (x,a) v 0 h := before_meets (D := Point n) hV a
  have hc := columns_ok he (r := .seq .fst (.seq .fst r)) (V := .seq .fst (.seq .fst V))
    (before_meets (D := Scalar) hr₁ y) hr' (before_meets (D := Scalar) hV₁ y) hv'
    ((hb.before (B := Point n) a).before (B := Scalar) y) hw₁ hy₁
  exact ⟨_,keep_meets ha (keep_meets hy' hc),renewal hy hv hl hn he hp ha' hk hbnd hsw⟩

end Expansion
end Rank2.Forest
