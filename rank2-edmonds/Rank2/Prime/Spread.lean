import Rank2.Prime.Odd

/-! The two coefficients at nonneighbors are independent of the chosen nonneighbor. -/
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
variable {p q : Fin m → Fin m}

def Spread (W : Cells m K) :=
  ∀ ⦃i j k⦄, Far W i j → Far W i k →
    P W j i + R W i j = P W k i + R W i k ∧ P W j i * R W i j = P W k i * R W i k

def sumsAt (W : Cells m K) (p : Fin m → Fin m) (i : Fin m) := P W (p i) i + R W i (p i)

theorem Spread.sums (h : Spread W) (hp : ∀ i, Far W i (p i)) :
    Sums W (sumsAt W p) :=
  fun i _ hn => (h hn (hp i)).1

theorem motion_product {s u a : K} (h : Standard W) (hf : Full W)
    (hz : Standard Z) (hm : Pulse.Model W Z i s u) (hr : Pulse.Rates W Z r a)
    (hn : Far W i j) :
    r i * (Pulse.A W i s j * Pulse.B W i s j) = Pulse.c W i s ^ 2 := by
  have he := hm.outgoing h (h.noEdge hn.2)
  rw [Pulse.clean_eq hz,hr.far hn] at he
  apply mul_right_cancel₀ (hf hn)
  rw [mul_right_comm]
  exact he

theorem motion_equal {s u a : K} (h : Standard W) (hf : Full W)
    (hz : Standard Z) (hm : Pulse.Model W Z i s u) (hr : Pulse.Rates W Z r a)
    (hn : Far W i j) (hn' : Far W i k) :
    Pulse.A W i s j * Pulse.B W i s j = Pulse.A W i s k * Pulse.B W i s k := by
  apply mul_left_cancel₀ (hr.pos i)
  rw [motion_product h hf hz hm hr hn,motion_product h hf hz hm hr hn']

theorem Silent.spread (h : Silent W (Support.all m)) (hf : Full W)
    (hg : Naji.Prime (Edge W)) : Spread W := by
  intro i j k hn hn'
  obtain ⟨Z,hs⟩ := Pulse.sample h i
  obtain ⟨r,v,hr⟩ := Pulse.sample_rates h hf hg hs
  have he := motion_equal (Pulse.lift_standard _ h.standard) ((Pulse.lift_full _ _).mpr hf)
    hs.silent.standard hs.forward hr (j := j) (k := k)
    (by rw [Pulse.lift_far]; exact hn) (by rw [Pulse.lift_far]; exact hn')
  simp only [Pulse.A,Pulse.B] at he
  have hu := Pulse.formal_ne W i
  constructor
  · apply sub_eq_zero.mp
    refine (Pulse.coefficients (b := P W j i * R W i j - P W k i * R W i k)
      hu.1 hu.2 ?_).1
    simp only [map_add,map_sub,map_mul]
    simp only [P,R,Pulse.lift,Matrix.map_apply] at he ⊢
    linear_combination he
  · apply sub_eq_zero.mp
    refine (Pulse.coefficients (a := P W j i + R W i j - (P W k i + R W i k))
      hu.1 hu.2 ?_).2
    simp only [map_add,map_sub,map_mul]
    simp only [P,R,Pulse.lift,Matrix.map_apply] at he ⊢
    linear_combination he

end Rank2.Prime
