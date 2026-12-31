import Rank2.Prime.Rich
import Rank2.Prime.LocalGap
import Rank2.Prime.LocalSwap

/-! A mismatch of a linear or quadratic triangle coefficient forces a local witness on the old or the shifted table. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

variable {m : ℕ} {K : Type} [Field K]
    {s : Support m} {t x : Fin m → K} {i j k l : Fin m}
    {a : Left m K} {b : Right m K} {C D : Mid m K} {W : Cells m K} {F G : Frames m K}
    {S : Mid m (Ext K)}
variable {f g r u v w : Fin m → K} {Z : Cells m K}

open scoped Matrix
namespace Numeric
open Rank2.Internal.Cut (src snk)
open Bridge
variable {y z : K} {T : Mid m K}

structure Fork (W : Cells m K) (k a b : Fin m) : Prop where
  left : Edge W a k
  right : Edge W b k
  far : Far W a b

structure Triangle (W : Cells m K) (i j k l : Fin m) : Prop where
  left : Edge W i k
  right : Edge W j k
  base : Edge W i j
  far : Far W k l

def atPair (W : Cells m K) (i j k : Fin m) :=
  P W j i + R W i j = P W k i + R W i k ∧
  P W j i * R W i j = P W k i * R W i k

theorem change_far {u : Fin m} (hs : Spread W) (h : Far W k l) (h' : Far W k u)
    (he : Pulse.Id W i j k l) : Pulse.Id W i j k u := by
  constructor
  · rw [←(hs h h').1,he.fst]
  rw [←(hs h h').2,he.snd]

theorem change_center {u : Fin m} (hw : Rich W) (hs : Spread W)
    (h : Triangle W i j k u) (hl : Edge W i l) (hk : Far W k l) (hj : Far W j l)
    (ha : Pulse.Id W i k j l) (hm : Mute W s)
    (h₁ : s i = true) (h₂ : s j = true) (h₃ : s k = true) (h₄ : s l = true) :
    Pulse.Id W i j k u :=
  change_far hs hk h.far (swap ha (hm.silent hw.standard) h₁ h₂ h₃ h₄ hw.full
    h.base h.left h.right hl hk hj)

structure Good (W : Cells m K) (k : Fin m) (y : K) : Prop where
  safe : Safe W k y
  kept : Pulse.Includes W (shift W k y)

theorem Good.rates (h : Good W k y) (hw : Rich W) (hz : Rich (shift W k y)) :
    ∃ r c, Pulse.Rates W (shift W k y) r c :=
  Numeric.rates hw hz hw.full hz.full (h.kept.full hz.standard hw.full).1.symm hw.prime

theorem Good.equal (h : Good W k y) (hw : Rich W) (hz : Rich (shift W k y))
    (hn : Far W k i) (hn' : Far W k j) :
    Pulse.A W k y i * Pulse.B W k y i = Pulse.A W k y j * Pulse.B W k y j := by
  obtain ⟨r,c,hr⟩ := h.rates hw hz
  exact motion_equal hw.standard hw.full hz.standard (model hw.standard h.safe) hr hn hn'

variable {a b : Fin m}

theorem Good.near (h : Good W k y) (hw : Rich W) (hz : Rich (shift W k y))
    (hr : Pulse.Rates W (shift W k y) r z) (hf : Fork W k a b)
    (hm : Mute W s) (ha : s a = true) (hb : s b = true) (hk : s k = true)
    (e : Edge W i k) : r i = 1 := by
  have hd := Pulse.locked hw.standard hw.full hf.far
  have hv := model hw.standard h.safe
  have ht := Numeric.near hv (hm.silent hw.standard) ha hb hk hf.left hf.right hd
  rw [Pulse.clean_eq hz.standard,hr.far hf.far] at ht
  rw [Pulse.near_equal hw.standard hv hr e hf.left]
  apply mul_right_cancel₀ (hw.full hf.far)
  rw [ht,one_mul]

theorem Good.pulse (h : Good W k y) (hw : Rich W) (hz : Rich (shift W k y))
    (ht : Triangle W i j k l) (hf : Fork W k a b)
    (hm : Mute W s) (ha : s a = true) (hb : s b = true) (hk : s k = true) :
    Pulse.value W k y i j = Pulse.A W k y l * Pulse.B W k y l * H W i j := by
  obtain ⟨r,v,hr⟩ := h.rates hw hz
  have h₁ := h.near hw hz hr hf hm ha hb hk ht.left
  have h₂ := h.near hw hz hr hf hm ha hb hk ht.right
  have hv := model hw.standard h.safe
  have he := motion_product hw.standard hw.full hz.standard hv hr ht.far
  have hp := Pulse.near_product hw.standard hv hr ht.left
  rw [h₁,one_mul,one_mul,← he] at hp
  rw [←value hw.standard h.safe,hr.edge ht.base,h₁,h₂,one_mul,one_mul,
    mul_left_cancel₀ (hr.pos k) hp]

end Numeric

end Rank2.Prime
