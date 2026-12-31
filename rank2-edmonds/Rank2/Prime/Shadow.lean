import Rank2.Prime.Center

/-! A silent comparison table agreeing in three of the four entries of every cell. -/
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

structure Match (W Z : Cells m K) : Prop where
  p : P W = P Z
  h : H W = H Z
  d : gap W = gap Z

def Shadow (W : Cells m K) := ∃ Z, Standard Z ∧ Sound Z ∧ Match W Z

namespace Match

theorem right (hm : Match W Z) : R W = R Z := by
  funext i j
  have hd : gap W i j = gap Z i j := by rw [hm.d]
  rw [gap,gap,hm.p] at hd
  linear_combination hd

theorem edges (hm : Match W Z) : Edge W = Edge Z := by
  funext i j
  rw [Edge,Edge,hm.h]

theorem far (hm : Match W Z) : Far W = Far Z := by
  funext i j
  rw [Far,Far,hm.h]

theorem positive (hm : Match W Z) : Positive W = Positive Z := by
  funext i
  simp only [Positive,hm.d]

theorem full (hm : Match W Z) (hf : Full W) : Full Z := by
  rw [Full,←hm.far,←hm.d]; exact hf

theorem half (hm : Match W Z) (hs : Half W) : Half Z := by
  constructor
  · rw [←hm.edges,←hm.positive]
    exact hs.separated
  · rw [←hm.far,←hm.positive,←hm.d]
    exact hs.on

theorem changed (hm : Match W Z) (h : Standard W) (hz : Standard Z)
    (f g r : Fin m → K) : Match (turn W f g r) (turn Z f g r) := by
  constructor
  · funext i j; rw [turn_P,turn_P,hm.p,hm.h]
  · exact hm.h
  · rw [h.turn_gap,hz.turn_gap,hm.d]

theorem equal (hm : Match W Z) (hq : ∀ i j, Q W i j = Q Z i j) : W = Z :=
  cells_ext (by rw [hm.p]; intros; rfl) hq (by rw [hm.h]; intros; rfl)
    (by rw [hm.right]; intros; rfl)

end Match

theorem Shadow.changed (hs : Shadow W) (h : Standard W) (f g r : Fin m → K) :
    Shadow (turn W f g r) := by
  obtain ⟨Z,hz,hs,hm⟩ := hs
  exact ⟨_,hz.changed f g r,hs.changed f g r,hm.changed h hz f g r⟩

theorem Shadow.back (hs : Shadow (turn W f g r)) (h : Standard W) : Shadow W := by
  have hh := hs.changed (h.changed ..) (-f) (-g+f*r) (-r)
  rwa [turn_undo] at hh

def blank (W : Cells m K) : Cells m K := fun i j =>
  cell (P W i j) 0 (H W i j) (R W i j)

theorem blank_standard (h : Standard W) : Standard (blank W) :=
  ⟨h.pivot,fun _ => rfl,h.loop,h.skew,h.rev,fun _ _ _ => (neg_zero : -(0 : K) = 0).symm⟩

theorem shadow_clear (h : Standard W) (hs : Half W) (hc : Clear W) (hf : First W) :
    Shadow W :=
  ⟨blank W,blank_standard h,lower_sound (blank_standard h)
    (Match.half (W := W) (Z := blank W) ⟨rfl,rfl,rfl⟩ hs) hc hf (fun _ _ => rfl),
    rfl,rfl,rfl⟩

end Rank2.Prime
