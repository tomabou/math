import Rank2.Prime.NumericMove

/-! Numerical displacement, support transport and the inverse relation. -/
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

theorem reverse (h : Standard W) (hs : Safe W k y) (hz : Standard (shift W k y)) :
    Pulse.Turn (shift W k y) W k := by
  have hf := canonical m K
  obtain ⟨T,hr,he⟩ := solve h hs hf (expansion W)
  obtain ⟨F,G,hf',hw⟩ := through h hs hf (expansion W) hr he
  have hv := (Pulse.pair hf hr hf'
    (by rw [expansion,Pulse.clean_eq h]; exact h)
    (by rw [hw]; exact hz)).2
  rw [hw,expansion,Pulse.clean_eq h] at hv
  exact hv

theorem transport (h : Standard W) (hs : Safe W k y) (hm : Mute W s) (hk : s k = true) :
    Mute (shift W k y) s := by
  obtain ⟨a,C,b,F,G,hf,hv,hw⟩ := hm
  obtain ⟨T,hr,he⟩ := solve h hs hf hw
  obtain ⟨F',G',hf',hw'⟩ := through h hs hf hw hr he
  obtain ⟨D,hD,hh⟩ := adjust hf' (advance C T)
  rw [hw'] at hD
  exact ⟨_,D,_,F',G',hf',(hh s 0).mpr (hv.shift le_rfl
    (fun i hi => by simp [spike_apply,show i ≠ k from fun eq => by subst i; simp [hk] at hi])
      hr 0),hD⟩

def PairOK (W : Cells m K) (i j : Fin m) :=
  H W i i = 0 ∧ H W j i = -H W i j ∧
    (Edge W i j → R W i j = P W j i ∧ Q W j i = -Q W i j)

theorem standard {V : Cells m K} (hh : ∀ i j, PairOK (clean V) i j) :
    Standard (clean V) :=
  ⟨fun _ => by simp [delta],fun _ => by simp,fun i => (hh i i).1,
    fun i j => (hh i j).2.1,fun i j e => ((hh i j).2.2 e).1,
    fun i j e => ((hh i j).2.2 e).2⟩

theorem mute_pair (hm : Mute (clean W) s) (hi : s i = true) (hj : s j = true) :
    PairOK (clean W) i j := by
  obtain ⟨a,C,b,F,G,hf,hv,hw⟩ := hm
  have hl := hv.local_conditions
  have hf' := hf.restrict s
  have hd := hf'.diag hl hi
  have hs := hf'.skew hl hi hj
  rw [hw] at hd hs
  refine ⟨hd,hs,?_⟩
  intro e
  have he : hit a C b i j ≠ 0 := by rw [hf'.hit C hi hj,hw]; exact e
  have hf₁ := hf'.edge_equal hl hi hj he
  have hf₂ := hf'.edge_cancel hl hi hj he
  rw [hw] at hf₁ hf₂
  constructor
  · simpa [R,P,defect,sub_eq_zero] using hf₁
  apply eq_neg_of_add_eq_zero_right
  simpa [Q,skewDefect] using hf₂

end Numeric

end Rank2.Prime
