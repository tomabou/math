import Rank2.OnlineDelay.Contract
import Rank2.OnlineRect.Panels

/-! Display a panel with the supplied rectangular multiplication
scheme. A caller can fix the strip count directly or derive it from
the length of the axis enumeration. -/
set_option autoImplicit false
namespace Rank2.OnlineDelay
open Online OnlineRect Forest Forest.Stripe Meso Meso.Delay
variable {m n p a b d s w H : ℕ} {q : Kernel}
  {A : Wire} {I J U V : Type} [Fintype I] [Fintype J] [Fintype U] [Fintype V]

noncomputable def cols [Address I] [Address V] (q : Kernel) (g : ℕ → ℕ)
    (o : View A I J (Line a)) (l : V → J) : Code A (Mat I V) :=
  o.showAt (q.cols g I V (Line a)) id l

noncomputable def rows [Address U] [Address J] (q : Kernel) (g : ℕ → ℕ)
    (o : View A I J (Line a)) (r : U → I) : Code A (Mat U J) :=
  o.showAt (q.rows g U J (Line a)) r id

noncomputable def matrix [Address I] [Address J] (q : Kernel) (b s : ℕ)
    (o : View A I J (Line a)) : Code A (Mat I J) :=
  o.showAt (q.sum I J (Line a) (steps b s)) id id

theorem panelCols [Address I] [Address V] (hr : Room m n p b d w H) (ha : a ≤ b)
    (h : Outer q (reach m) (8*b) (8*d) w H) {g : ℕ → ℕ}
    (hs : s ≤ reach m) (hi : Fintype.card I ≤ reach m) (hv : Fintype.card V ≤ reach m)
    (hl : Fintype.card V ≤ 8*s) (hg : g (Fintype.card V) = steps d s)
    (o : View A I J (Line a)) (l : V → J) :
    Delay.Panel o id l (cols q g o l) (getW 129 d w s) (striped m H) := by
  obtain ⟨ht,hm⟩ := hr.controls ha
  rw [←price_eq]
  have hz := h.ratedCols hs hi (covers hr.pos hl) ht hv (ht.trans hm) hg
  exact ⟨fun K _ _ z h u v ho => (show_ok hz ho id l).run⟩

theorem panelRows [Address U] [Address J] (hr : Room m n p b d w H) (ha : a ≤ b)
    (h : Outer q (reach m) (8*b) (8*d) w H) {g : ℕ → ℕ}
    (hs : s ≤ reach m) (hj : Fintype.card J ≤ reach m) (hu : Fintype.card U ≤ reach m)
    (hl : Fintype.card U ≤ 8*s) (hg : g (Fintype.card U) = steps d s)
    (o : View A I J (Line a)) (r : U → I) :
    Delay.Panel o r id (rows q g o r) (getW 129 d w s) (striped m H) := by
  obtain ⟨ht,hm⟩ := hr.controls ha
  rw [←price_eq]
  have hz := h.ratedRows hs (covers hr.pos hl) hj ht hu (ht.trans hm) hg
  exact ⟨fun K _ _ z h u v ho => (show_ok hz ho r id).run⟩

theorem panel [Address I] [Address J] (h : Inner q (reach m) (reach m) (8*b) w H)
    (hb : 0 < b) (hn : b ≤ width m) (hs : s ≤ m) (ha : a ≤ b+s)
    (hi : Fintype.card I ≤ reach m) (hj : Fintype.card J ≤ reach m)
    (o : View A I J (Line a)) :
    Delay.Panel o id id (matrix q b s o) (getW 129 b w s) (striped m H) := by
  have h₀ : s ≤ reach m := by unfold reach width;omega
  have h₁ : Fintype.card (Line a) ≤ reach m := by rw [line_size];unfold reach width at *;omega
  have h₂ : Fintype.card (Line a) ≤ steps b s * (8*b) := by
    have := cover hb s
    have := Nat.le_mul_of_pos_left b (unitSteps b s)
    rw [line_size,Nat.mul_left_comm]
    omega
  rw [←price_eq]
  have hz := h.rated h₀ hi hj h₂ hj h₁
  exact ⟨fun K _ _ z h u v ho => (show_ok hz ho id id).run⟩

end Rank2.OnlineDelay
