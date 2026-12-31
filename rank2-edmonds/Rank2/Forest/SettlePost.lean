import Rank2.Forest.SettleWide
import Rank2.Forest.RowEarlier

/-! Complete the post-shift dispatch including all three capacity
decisions. Check both pivot maps before requesting a sorted
layout. This also permits execution on inconsistent external registers
where no sorting equivalence exists. No intermediate numerical test or refresh is discarded. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch
open Internal Space Meso Meso.Delay Code Run Circuit Transfer
open scoped Classical

variable {m n p c u h d : ℕ} {K : Type} [Field K] [DecidableEq K]
    {f : Rates} {j : Design m n p} {s : Lane m p} {e : Departure s}
    {A B : Wire} {a : A K} {b : B K} {g : Gauge K}
    {M : Crossing e d n K} {r : Link A e d n}

namespace Link
variable {q : Thin.Choice (Fin p)} {y : Top e q K}
    {z : Code A (Top e q)} {H : Draft.Shape e.flight.ledger}
    {w : Code A (Expansion.Columns m p)} {v : Expansion.Columns m p K}

def post (r : Link A e d n) (f : Rates) (j : Design m n p)
    (he : s.delay+e.size ≤ j.block) (H : Draft.Shape e.flight.ledger)
    (w : Code A (Expansion.Columns m p)) (z : Code A (Top e q)) :
    Flow A (Scene.wire (m := m) (p := p) d n) :=
  (Meter.admitted H j.block).bind fun
    | some U => (upWith f j r he U z).retain.bind fun t =>
      if Function.Injective (finalMap e q t) then
        finish (r.pull .fst) f j he H (.seq .fst w) .snd
      else .fail
    | none => skip r f j he H w

def postH (f : Rates) (j : Design m n p) (h : ℕ) :=
  max (max (secondH f j h) (finishH f j h)) (skipH f j h)

theorem posted (hr : r.Reads g a M) (hc : M.Correct f j g c u h)
    (he : s.delay+e.size ≤ j.block)
    (hw : Ref g w a v) (hh : Rebuild.Shaped g c M.mid M.right H v)
    (hy : FirstReady f j g h M q y) (hz : Ref g z a y) :
    Flows g (post r f j he H w z) a
      (fun T x l => Scene.Passed f j g c u h M T x ∧ l ≤ 2*Meter.price m + Dues.phase f j e T)
      (postH f j h) := by
  refine Flows.weaken (Flows.bind (b:=postH f j h) (Meter.admitted_ok g a H j.block) ?_)
    (max_le (Nat.zero_le _) le_rfl)
  rintro t₀ x₀ w₀ ⟨⟨ht₀,hx₀⟩,hw₀⟩
  subst t₀ x₀
  by_cases hb : s.spent + 2*e.size + (extras H).card ≤ j.block
  · rw [ite_eq_left hb]
    have hs := upMore_ok hr hc he hy hz hb
    refine Flows.weaken (Flows.bind hs.retain ?_) (le_max_left ..)
    rintro t ⟨a',V⟩ k ⟨⟨ha,hV⟩,hk⟩
    change a' = a at ha
    subst a'
    rw [ite_eq_left (show Function.Injective (finalMap e q t) from hV.normal.injective)]
    have ht := finished (hr.pull (Ref.fst ..)) hc he (hw.before _) hh (Ref.snd ..) hV hb hk
    exact ht.change fun _ _ _ h => ⟨h.1,by have := h.2; omega⟩
  · rw [ite_eq_right hb]
    have ht := skipped hr hc he hw hh (lt_of_not_ge hb)
    exact Flows.weaken (Flows.change ht fun _ _ _ h => ⟨h.1,by have := h.2; omega⟩)
      (le_max_right ..)

def shape (r : Link A e d n) (T : Assets f d m p) (j : Design m n p)
    (he : s.delay+e.size ≤ j.block) (z : Code A (Top e q)) :
    Flow A (Scene.wire (m := m) (p := p) d n) :=
  (unfoldTop r T j he q z).retain.bind fun H =>
    post (r.pull .fst) f j he H .snd (.seq .fst z)

def ChargedAll (T : Assets f d m p) (j : Design m n p) (g : Gauge K) (c u h : ℕ)
    (M : Crossing e d n K) (Q : Scene m p) (x : Scene.wire d n Q K) (v : ℕ) :=
  Scene.Passed f j g c u h M Q x ∧ v ≤ Dues.whole T j e Q

def shapeH (f : Rates) (j : Design m n p) (c h : ℕ) :=
  max (wakeH f j c h) (postH f j h)

theorem shaped {k : ℕ} (T : Assets f d m p)
    (hr : r.Reads g a M) (hc : M.Correct f j g c u h)
    (he : s.delay+e.size ≤ j.block) (hb : s.spent + 2*e.size ≤ j.block)
    (hy : FirstReady f j g h M q y) (hz : Ref g z a y) (hk : k ≤ firstW f j e) :
    Flows g (shape r T j he z) a
      (fun Q x l => Scene.Passed f j g c u h M Q x ∧
        k+l ≤ 2*Meter.price m + Dues.movement T j e Q) (shapeH f j c h) := by
  refine Flows.bind (unfolds T hr hc he hb hy hz).retain ?_
  rintro H ⟨a',v⟩ l ⟨⟨ha,hh⟩,hl⟩
  change a' = a at ha
  subst a'
  have hs := posted (hr.pull (Ref.fst ..)) hc he (Ref.snd ..) hh hy (hz.before _)
  exact hs.change fun Q _ _ h =>
    ⟨h.1,by unfold Dues.movement; have := h.2; omega⟩

def update (r : Link A e d n) (T : Assets f d m p) (j : Design m n p)
    (h₀ : s.delay ≤ j.block) : Flow A (Scene.wire (m := m) (p := p) d n) :=
  .branch (Meter.permit e j.block)
    (if hx : s.spent + 2*e.size ≤ j.block ∧ s.delay+e.size ≤ j.block then
      (up f j r hx.2).retain.bind fun q =>
        if Function.Injective (entry e q) then
          shape (r.pull .fst) T j hx.2 .snd
        else .fail
    else .fail)
    (overflow j T r h₀)

def updateH (f : Rates) (j : Design m n p) (c h : ℕ) :=
  max (max (firstH f j h) (shapeH f j c h)) (max (f.fullH j h) (replaceH f m p c h))

theorem updated (T : Assets f d m p)
    (h₀ : s.delay ≤ j.block) (hr : r.Reads g a M) (hc : M.Correct f j g c u h) :
    Flows g (update r T j h₀) a (ChargedAll T j g c u h M) (updateH f j c h) := by
  refine Flows.weaken (Flows.branch (b:=updateH f j c h) (Meter.permit_ok g a e j.block) ?_)
    (max_le (Nat.zero_le _) le_rfl)
  rw [Nat.sub_add_cancel (Meter.price_pos m)]
  by_cases hx : s.spent + 2*e.size ≤ j.block ∧ s.delay+e.size ≤ j.block
  · rw [ite_eq_left (decide_eq_true hx),dite_eq_left hx]
    refine Flows.weaken (Flows.bind (up_ok hr hc hx.2 hx.1).retain ?_) (le_max_left ..)
    rintro q ⟨a',y⟩ k ⟨⟨ha,hy⟩,hk⟩
    change a' = a at ha
    subst a'
    rw [ite_eq_left (show Function.Injective (entry e q) from hy.insert.normal.injective)]
    have hh := shaped T (hr.pull (Ref.fst ..)) hc hx.2 hx.1 hy (Ref.snd ..) hk
    exact Flows.change hh fun _ _ _ h =>
      ⟨h.1,by unfold Dues.whole; have := h.2; omega⟩
  · rw [ite_eq_right (mt of_decide_eq_true hx)]
    have hs := hc.start.fits.held
    have hf := overflow_ok T h₀ hr hc (by omega)
    refine Flows.weaken (Flows.change hf ?_) (le_max_right ..)
    rintro Q x w ⟨⟨hp,U,rfl⟩,hw⟩
    have hb := hw.trans (Dues.core_overflow T j e U)
    exact ⟨hp,by unfold Dues.whole; omega⟩

end Link
end Rank2.Forest.Epoch
