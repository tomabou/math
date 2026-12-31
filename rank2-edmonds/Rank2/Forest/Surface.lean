import Rank2.Forest.InstallRegs

/-! Complete the main update after a successful screen. The
combinatorial capacity checks follow from the selected pivots. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch
open Internal Space Meso Meso.Delay Code Run Circuit Transfer
open scoped Classical

variable {m n p c u h d : ℕ} {K : Type} [Field K] [DecidableEq K]
    {f : Rates} {j : Design m n p} {s : Lane m p} {e : Departure s}
    {A B : Wire} {a : A K} {b : B K} {g : Gauge K}
    {M : Crossing e d n K} {r : Link A e d n}

open Link
variable {q t : Thin.Choice (Fin p)} {V : Supply e q t K}
    {y : Expansion.Columns m p K}

namespace Swing
variable {D : Swing e} {w : Code A (Expansion.Columns m p)}
    {l : Thin.Choice (Line m)} {U : Extended s.I (Line m) l K}

variable {v : Curtain D.Z (pivot s l)} {x : v.wire K}

variable {z : Code A (Extended s.I (Line m) l)} {i : Code A (Supply e q t)}
    {k : Code A (Cup.Pair n D.Z (pivot s l))} {o : Code A v.wire}


def weave (D : Swing e) (r : Link A e d n) (f : Rates) (j : Design m n p)
    (he : s.delay+e.size ≤ j.block) (w : Code A (Expansion.Columns m p))
    (i : Code A (Supply e q t)) (z : Code A (Extended s.I (Line m) l))
    (k : Code A (Cup.Pair n D.Z (pivot s l))) :
    Flow A (Scene.wire (m := m) (p := p) d n) :=
  (D.patch r f j he l z).retain.bind fun v =>
    D.showLive (r.pull .fst) (.seq .fst w) (.seq .fst i) (.seq .fst z)
      (.seq .fst k) v .snd

theorem woven (hr : r.Reads g a M) (hc : M.Correct f j g c u h)
    (he : s.delay+e.size ≤ j.block) (hw : Ref g w a y) (hD : D.Valid g c M y)
    (hi : Ref g i a V) (hv : Supplied f j g h M D.H q t V)
    (hz : Ref g z a U) (hu : Stretched f j g h M D y l U)
    (hk : Ref g k a (Cup.pack D.Z (pivot s l) M.left M.mid))
    (hb : D.spent ≤ j.block) :
    Arrives g (D.weave r f j he w i z k) a (LiveAt f j g c u h M D)
      (patchW f j D) (patchH f j h) := by
  refine Arrives.bind_right (v := 0) (b := 0) (patched hr hc he hD hu hz hb).retain
    le_rfl (max_eq_left (Nat.zero_le _)).le ?_
  rintro v ⟨x',x⟩ ⟨he,hx⟩
  change x' = a at he
  subst x'
  exact showLive_ok (hr.pull (Ref.fst ..)) hc (hw.before _) hD (hi.before _) hv
    (hz.before _) hu (hk.before _) (Ref.snd ..) hx hb

def refresh (D : Swing e) (r : Link A e d n) (f : Rates) (j : Design m n p)
    (he : s.delay+e.size ≤ j.block) (w : Code A (Expansion.Columns m p))
    (i : Code A (Supply e q t)) (z : Code A (Extended s.I (Line m) l)) :
    Flow A (Scene.wire (m := m) (p := p) d n) :=
  if H : Fintype.card s.I ≤ 4*j.block ∧ Fintype.card (SpaceIndex s l) ≤ 4*j.block ∧
      Function.Injective (pivot s l) ∧ Fintype.card (Second e q t) ≤ width m then
    .keep (renew D r f j he l H.1 H.2.1)
      (weave D (r.pull .fst) f j he (.seq .fst w) (.seq .fst i) (.seq .fst z) .snd)
  else .fail

theorem refreshed (hr : r.Reads g a M) (hc : M.Correct f j g c u h)
    (he : s.delay+e.size ≤ j.block) (hw : Ref g w a y) (hD : D.Valid g c M y)
    (hi : Ref g i a V) (hv : Supplied f j g h M D.H q t V)
    (hz : Ref g z a U) (hu : Stretched f j g h M D y l U)
    (hb : D.spent ≤ j.block) :
    Arrives g (D.refresh r f j he w i z) a (LiveAt f j g c u h M D)
      (renewW f j D + patchW f j D) (max (f.upH j h) (patchH f j h)) := by
  have ha := hc.start.fits.main.trans hc.start.fits.room
  have ht := (hu.space hc).trans hb
  have H : Fintype.card s.I ≤ 4*j.block ∧ Fintype.card (SpaceIndex s l) ≤ 4*j.block ∧
      Function.Injective (pivot s l) ∧ Fintype.card (Second e q t) ≤ width m :=
    ⟨by omega,by omega,hu.normal.injective,hv.bound.trans (D.extra.trans (hb.trans j.terms.bound))⟩
  rw [refresh,dite_eq_left H]
  exact Arrives.keep (renewed hr hc he hD hu H.1 H.2.1) (woven (hr.pull (Ref.fst ..))
    hc he (hw.before _) hD (hi.before _) hv (hz.before _) hu (Ref.snd ..) hb)

def resume (D : Swing e) (r : Link A e d n) (f : Rates) (j : Design m n p)
    (he : s.delay+e.size ≤ j.block) (w : Code A (Expansion.Columns m p))
    (i : Code A (Supply e q t)) :
    Flow A (Scene.wire (m := m) (p := p) d n) :=
  (stretch D r f j he w).retain.bind fun _ =>
    refresh D (r.pull .fst) f j he (.seq .fst w) (.seq .fst i) .snd

def resumeW (f : Rates) (j : Design m n p) (D : Swing e) :=
  stretchW f j D + (renewW f j D + patchW f j D)

def resumeH (f : Rates) (j : Design m n p) (h : ℕ) :=
  max (stretchH f j h) (max (f.upH j h) (patchH f j h))

theorem resumed (hr : r.Reads g a M) (hc : M.Correct f j g c u h)
    (he : s.delay+e.size ≤ j.block) (hw : Ref g w a y) (hD : D.Valid g c M y)
    (hi : Ref g i a V) (hv : Supplied f j g h M D.H q t V)
    (hb : D.spent ≤ j.block) :
    Arrives g (D.resume r f j he w i) a (LiveAt f j g c u h M D)
      (resumeW f j D) (resumeH f j h) := by
  refine Arrives.bind (stretched hr hc he hw hD hb).retain ?_
  rintro l ⟨a',U⟩ ⟨ha,hU⟩
  change a' = a at ha
  subst a'
  exact refreshed (hr.pull (Ref.fst ..)) hc he (hw.before _) hD (hi.before _) hv
    (Ref.snd ..) hU hb

end Swing
end Rank2.Forest.Epoch

