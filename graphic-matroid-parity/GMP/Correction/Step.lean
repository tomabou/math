import GMP.Correction.Span

/-! # Closure of scalar corrections under one two-column elimination -/

namespace GMP.Queries.Channels

open Anchor (Cuts Respects Item)
open Keys (Bit)
open UMP.Root.UnitStep

variable {c L : ℕ} {R J : Type} {D E : Cuts}
  {P Q : R → Prop} {axes : R → List ℕ} {A B F H : R → Bit}
  {f g j : ℕ → Bit} {xs ys : List ℕ}


variable (p : Pivot J Bit) (u : J → Bit)

def loss (v w : Bit) : Bit :=
  (v * p.w p.f - p.v p.f * w) / p.det * u p.e +
    (p.v p.e * w - v * p.w p.e) / p.det * u p.f

theorem removed (x : J) : p.update u x = u x - loss p u (p.v x) (p.w x) := by
  rw [loss,sub_add_eq_sub_sub]
  rfl

theorem loss_add (v w a b : Bit) : loss p u (v+a) (w+b) = loss p u v w + loss p u a b := by
  unfold loss
  ring

theorem exposed (f g j : ℕ → Bit) (xs : List ℕ) :
    sumOn (fun i => f i - loss p u (g i) (j i)) xs =
      sumOn f xs - loss p u (sumOn g xs) (sumOn j xs) := by
  induction xs with
  | nil => simp [sumOn,loss]
  | cons x xs ih =>
    simp only [sumOn,List.map_cons,List.sum_cons] at *
    rw [ih,loss_add]
    abel

theorem Expansion.pivot (name : R → J) (old : Expansion D c L P axes A (fun x => u (name x)))
    (v : ∃ g, Flat D c L g ∧ ∀ x, P x → p.v (name x) = sumOn g (axes x))
    (w : ∃ j, Flat D c L j ∧ ∀ x, P x → p.w (name x) = sumOn j (axes x))
    (eq : ∀ x, P x → B x = p.update u (name x)) :
    Expansion D c L P axes A B := by
  obtain ⟨f,h,s⟩ := old
  obtain ⟨g,t,l⟩ := v
  obtain ⟨j,r,d⟩ := w
  refine ⟨fun i => f i - loss p u (g i) (j i),?_,fun x hx => ?_⟩
  · intro i hi k hk e
    dsimp only
    rw [h i hi k hk e,t i hi k hk e,r i hi k hk e]
  dsimp only at s
  rw [eq x hx,removed,s x hx,l x hx,d x hx,exposed,add_sub_assoc]

end GMP.Queries.Channels
