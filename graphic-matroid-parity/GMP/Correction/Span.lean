import GMP.Queries.Channels.Column
import GMP.Panels.Preserve

/-!
# The effect of earlier pivots on a surviving row

One scalar function, constant between successive cuts, accounts for
all changes since the opening date. The function is used only in
the proof. No vector of coefficients is computed by the program.
-/

namespace GMP.Queries.Channels

open Anchor (Cuts Respects Item)
open Keys (Bit)
open UMP.Root.UnitStep

variable {c L : ℕ} {R J : Type} {D E : Cuts}
  {P Q : R → Prop} {axes : R → List ℕ} {A B F H : R → Bit}
  {f g j : ℕ → Bit} {xs ys : List ℕ}


def Expansion (D : Cuts) (c L : ℕ) (P : R → Prop) (axes : R → List ℕ)
    (A B : R → Bit) :=
  ∃ f, Flat D c L f ∧ ∀ y, P y → B y = A y + sumOn f (axes y)

theorem sum_none (xs : List ℕ) : sumOn (fun _ => 0) xs = 0 := by
  simp [sumOn]

theorem Expansion.id (D : Cuts) (c L : ℕ) (P : R → Prop) (axes : R → List ℕ)
    (A : R → Bit) : Expansion D c L P axes A A :=
  ⟨fun _ => 0,fun _ _ _ _ _ => rfl,fun _ _ => by rw [sum_none,add_zero]⟩

theorem Expansion.on (w : Expansion D c L P axes A B)
    (incl : ∀ i, Q i → P i) (cuts : ∀ i, D c i → E c i) :
    Expansion E c L Q axes A B := by
  obtain ⟨f,h,t⟩ := w
  exact ⟨f,fun i hi j hj e => h i hi j hj (fun k hk => e k (cuts _ hk)),
    fun i hi => t _ (incl _ hi)⟩

theorem sum_add (f g : ℕ → Bit) (xs : List ℕ) :
    sumOn (fun i => f i + g i) xs = sumOn f xs + sumOn g xs := by
  induction xs with
  | nil => exact (add_zero _).symm
  | cons x xs ih =>
    simp only [sumOn,List.map_cons,List.sum_cons] at *
    rw [ih,add_add_add_comm]

theorem sum_hits (xs ys : List ℕ) :
    sumOn (fun i => contacts [i] ys) xs = contacts xs ys := by
  induction xs with
  | nil =>
    have yes := contacts_left [] [] ys
    exact add_left_cancel (show contacts [] ys + 0 = contacts [] ys + contacts [] ys
      by rw [add_zero]; exact yes)
  | cons x xs ih =>
    change contacts [x] ys + sumOn _ xs = _
    rw [ih,← contacts_left]; rfl

theorem Expansion.add (v : Expansion D c L P axes A B) (w : Expansion D c L P axes F H) :
    Expansion D c L P axes (fun i => A i + F i) (fun i => B i + H i) := by
  obtain ⟨f,h,t⟩ := v
  obtain ⟨g,l,u⟩ := w
  refine ⟨fun i => f i + g i,fun i hi j hj e =>
    congrArg₂ (· + ·) (h i hi j hj e) (l i hi j hj e),fun i hi => ?_⟩
  dsimp only
  rw [sum_add,t _ hi,u _ hi,add_add_add_comm]

theorem Expansion.column (v : Expansion D c L P axes A B)
    (cut : ∀ i ∈ ys, D c i) (eq : ∀ i, P i → A i = contacts (axes i) ys) :
    ∃ f, Flat D c L f ∧ ∀ i, P i → B i = sumOn f (axes i) := by
  obtain ⟨f,h,t⟩ := v
  refine ⟨fun k => contacts [k] ys + f k,fun i hi j hj e =>
    congrArg₂ (· + ·) (scalar_flat cut i hi j hj e) (h i hi j hj e),fun i hi => ?_⟩
  rw [sum_add,sum_hits,t _ hi,eq _ hi]

end GMP.Queries.Channels
