import Rank2.Prime.CycleFlux

/-! An inconsistent extension always exposes a faulty triangle through its new vertex. -/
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
variable {c : K}

namespace Two
open scoped Classical

def Triangle (W : Cells m K) (r : Fin m → K) (i j k : Fin m) :=
  weight W r i j + weight W r j k = weight W r i k

theorem reverse (ht : (2:K) = 0) (W : Cells m K) (r : Fin m → K) (i j : Fin m) :
    weight W r i j = -weight W r j i := by
  unfold weight
  linear_combination ht

theorem Triangle.rotate (ht : (2:K) = 0) (h : Triangle W r i j k) :
    Triangle W r j k i := by
  unfold Triangle at *
  rw [reverse ht W r k i,reverse ht W r j i]
  linear_combination h

theorem obstruct (ht : (2:K) = 0) (hm : Magnitude W r c)
    (hw : Standard W) (hs : Straight W) {A : Fin m → Prop}
    (hf : ∀ ⦃a b c⦄, (a = i ∨ A a) → (b = i ∨ A b) → (c = i ∨ A c) →
      Far W a b → Edge W a c → Edge W b c → first W a b c = 0) (hi : ¬A i) (hp : Linked (Edge W) A j k)
    (he : ∀ ⦃a b⦄, A a → A b → Edge W a b → t a - t b = weight W r a b)
    (e : Edge W i j) (g : Edge W i k)
    (hn : weight W r i j + t j ≠ weight W r i k + t k) :
    ∃ a b, Edge W i a ∧ Edge W i b ∧ Edge W a b ∧ ¬ Triangle W r i a b := by
  obtain ⟨n,v,h⟩ := shortest (x := fun a => weight W r i a + t a) hp e g hn
  have hh := h.ne
  rcases n with (_|_|n)
  · exact (hh rfl).elim
  · refine ⟨v 0,v 1,h.first,h.last,h.next 0 (by omega),?_⟩
    intro h'
    apply hh
    unfold Triangle at h'
    linear_combination h' + he (h.inside 0 (by omega)) (h.inside 1 le_rfl) (h.next 0 (by omega))
  exfalso
  apply hh
  have h₁ (a : ℕ) (ha : a ≤ n+2+1) : wrap i v a = i ∨ A (wrap i v a) := by
    cases a with
    | zero => exact Or.inl rfl
    | succ a => exact Or.inr (h.inside a (by omega))
  apply (h.border hi (by omega)).balance hw hs ht hm
    (fun a b c ha hb hc => hf (h₁ a ha) (h₁ b hb) (h₁ c hc))
  rintro (_|a) ha hb
  · omega
  exact he (h.inside a (by omega)) (h.inside (a+1) (by omega)) (h.next a (by omega))

theorem of_pulse (ht : (2:K) = 0) (hm : Magnitude W r c) (hw : Standard W)
    (e : Edge W i k) (g : Edge W j k) (f : Edge W i j)
    (hn : Far W k l) (h : Pulse.Id W i j k l) :
    Triangle W r i j k := by
  have hh := h.fst
  rw [Pulse.linear,hw.reverse f,hw.reverse e,edge ht hm e,edge ht hm g,edge ht hm f,
    far ht hm hn] at hh
  have h₁ := hm.site i
  have h₂ := hm.site j
  have h₃ := hm.site k
  have h₄ := hm.common
  unfold Triangle weight slot
  field_simp at hh ⊢
  linear_combination hh + (r i * (r j * r k + r j * P W l k - r j * P W j k)) * ht

end Two

end Rank2.Prime
