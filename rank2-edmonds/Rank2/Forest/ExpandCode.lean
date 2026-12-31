import Rank2.Forest.Refresh

/-!
# Activation pass
The control outcome is a finite active mask and its persistent
pointers. The register result holds the probe and its current image.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Expansion
open Internal Code Run Fast Polynomial
open scoped Classical

variable {m p n d w h c u t : ℕ} {K : Type} [Field K] [DecidableEq K]
    {A : Wire} {x : A K} {g : Gauge K}
    {Y : Memory m p} {L : Expansion m p} {e : Fin n → Fin p}
    {C : Mid m K} {R : EntryTable m p K} {v : Probe p K}
    {r : Code A (Mat (Line m) (Fin n))} {V : Code A (Mat (Fin p) Unit)}
    {b : Bank A (Line m) Unit} {f : Bank A (Line m) (Line m)}
    {Z : Code A (Point d)} {z : Fin d → K}
    {q : Avoid d (m*4) 2} {P Q : ℕ[X]}
    {s : Separate d (m*2) n} {E : Support m} {a : Pointers E p}

def run (Y : Memory m p) (a : Pointers E p) (Z : Code A (Point d)) (e : Fin n → Fin p)
    (r : Code A (Mat (Line m) (Fin n))) (V : Code A (Mat (Fin p) Unit))
    (b : Bank A (Line m) Unit) (f : Bank A (Line m) (Line m))
    (s : Separate d (m*2) n) (q : Avoid d (m*4) 2) :
    Flow A (fun _ : Expansion m p => Columns m p) :=
  (detect a e (Code.get r)).bind fun L =>
    if Y.forest.active = L.region then .send L (.pair V (matrix b))
    else .send L (refresh Y Z e r V b f s q)

structure Updated (Y : Memory m p) (g : Gauge K) (c : ℕ) (C : Mid m K)
    (R : EntryTable m p K) (L : Expansion m p) (w : Columns m p K) : Prop where
  correct : Correct R L
  extendsOld : Inside Y.forest.active L.region
  current : Matrix.of w.2 = R * Matrix.of w.1
  live : Renewal Y L g c C R w.1

def work (m p n w u t : ℕ) :=
  m*(2*n*(4+4)) + (matCost (m*2) 1 w + freshW m p n w u t)

def peak (P Q : ℕ[X]) (m n c h : ℕ) :=
  max h (freshH P Q m n c h)

theorem executed (hq : Avoids q t P) (hs : Separates s u Q)
    (hz : Stage.Alphabet g c z) (hZ : Meets (Z.run (height g) x) z 0 c)
    (hy : Y.Compatible C R v) (hv : Small g (Y.allowance c) v)
    (he : Function.Injective e) (hp : Panel E R e) (ha : a.Valid R)
    (hi : Inside E Y.forest.active)
    (hr : Reads g r x (R.submatrix id e) 0 h) (hr' : Small g h (R.submatrix id e))
    (hV : Reads g V x v 0 h) (hv' : Small g h v)
    (hb : Delivers g b x (R*v) w h) (hf : Delivers g f x C w h) :
    Arrives g (run Y a Z e r V b f s q) x (Updated Y g c C R)
      (work m p n w u t) (peak P Q m n c h) := by
  unfold run
  have hd := detected hp ha (Delivers.read hr hr')
  refine Arrives.bind_right hd (v := matCost (m*2) 1 w + freshW m p n w u t)
    (b := peak P Q m n c h) le_rfl (by unfold peak; omega) ?_
  rintro L _ ⟨hl,rfl⟩
  split
  · next hn =>
    have hg := hb.pack
    simp only [Line,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit] at hg
    refine Arrives.send ((pair_meets hV hg).weaken (by omega) (by unfold peak; omega))
      ⟨hl,hl.contains hy.live,rfl,unchanged hy hv hn⟩
  · next hn =>
    obtain ⟨v',hx,hu⟩ := refreshed hq hs hz hZ hy hv hl hn he (hp.mono hi) hr hr'
      hV hv' hb hf
    exact Arrives.send (hx.weaken (Nat.le_add_left ..) (le_max_right ..))
      ⟨hl,hl.contains hy.live,rfl,hu⟩

end Rank2.Forest.Expansion
