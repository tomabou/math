import Rank2.Prime.Shear

/-! A restriction witness can be transported by a global change of frame. -/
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

def Mute (W : Cells m K) (s : Support m) :=
  ∃ (a : Left m K) (C : Mid m K) (b : Right m K) (F G : Frames m K),
    Framed a b (Support.all m) F G ∧ Vanishes a C b s 0 ∧ cells F C G = W

theorem Mute.silent (h : Mute W s) (hw : Standard W) : Silent W s := by
  obtain ⟨a,C,b,F,G,hf,hv,he⟩ := h
  exact ⟨hw,a,C,b,F,G,0,hf.restrict s,hv,he⟩

theorem mute (hl : Local a C b (Support.all m)) (ha : Active a b (Support.all m))
    (hv : Vanishes a C b s 0) : Mute (clean (Rect.normal a C b)) s := by
  obtain ⟨D,he,h⟩ := adjust (hl.framed ha) C
  exact ⟨a,D,b,_,_,hl.framed ha,(h s 0).mpr hv,he⟩

theorem Mute.changed (h : Mute W s) (f g r : Fin m → K) : Mute (turn W f g r) s := by
  obtain ⟨a,C,b,F,G,hf,hv,he⟩ := h
  obtain ⟨D,hu,h⟩ := at_turn hf C f g r
  rw [he] at hu
  exact ⟨a,D,b,_,_,shear_framed hf r,(h _ _).mpr hv,hu⟩

theorem Mute.mono (h : Mute W s) {u : Support m} (hu : u ≤ s) : Mute W u := by
  obtain ⟨a,C,b,F,G,hf,hv,he⟩ := h
  exact ⟨a,C,b,F,G,hf,hv.mono hu 0,he⟩

def canonL (m : ℕ) (K : Type) [Field K] : Left m K :=
  Matrix.of fun _ i => (1 : Mat2 K) 1 i.2

def canonR (m : ℕ) (K : Type) [Field K] : Right m K :=
  Matrix.of fun i _ => (1 : Mat2 K) i.2 0

theorem canonical (m : ℕ) (K : Type) [Field K] :
    Framed (canonL m K) (canonR m K) (Support.all m) 1 1 :=
  ⟨fun _ _ => Matrix.one_mul _,fun _ _ _ => rfl,fun _ _ _ => rfl⟩

theorem expansion (W : Cells m K) : cells 1 (Star.expand W) 1 = W := by
  funext i j
  simp only [cells,Pi.one_apply,Matrix.one_mul,Matrix.mul_one]
  rfl

theorem Sound.mute (h : Sound W) : Mute W (Support.all m) :=
  ⟨_,_,_,_,_,canonical m K,h (canonical m K) (expansion W),expansion W⟩

theorem Sound.silent (h : Sound W) (hw : Standard W) : Silent W (Support.all m) :=
  h.mute.silent hw

theorem Sound.conclude (h : Sound (clean (Rect.normal a C b)))
    (hl : Local a C b (Support.all m)) (ha : Active a b (Support.all m)) :
    Vanishes a C b (Support.all m) 0 := by
  obtain ⟨D,he,hv⟩ := adjust (hl.framed ha) C
  exact (hv _ _).mp (h (hl.framed ha) he)

end Rank2.Prime
