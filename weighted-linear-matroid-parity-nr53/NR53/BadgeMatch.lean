import NR53.Badge
import NR53.BadgeUnseal
import NR53.BadgeUse

/-! The family at a saved node is insensitive to the positive length chosen in its open interval. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys
open Finset Matrix Module Skew Skew.Hubs Front Wedge Wedge.Recover Reprice Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {i j : Fin n}
  {root : Fin n → Fin n} {A B : Matrix (Fin n) (Fin n) F}
  {u : Fin n → Fin n → F}
  {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {o : H → Prop}
  {K L : Type} [DecidableEq L] {τ : Task K n} {f : L → K}
  {T : Set H} {Z : Finset (Fin n)} {J : Finset L} {w : ℤ}
variable {pay : L → ℤ} {Q : H → Tagged F (Fin n) L}
variable {α : Fin n → L → Prop} {X : Set (Fin n)} {q : Tagged F (Fin n) L}
variable {v v' : Inventory F L n}

section

def Flexible (s : Fin n → ℤ) (v : Inventory F L n) :=
  ∀ {p j a X q r}, Realizes p s (forget q) (stars F j X) →
    v p j a X q → (∃ t, ∀ i ∈ X, i ≠ j → r i = p i + t) → v r j a X q

theorem ordinary_at (a : L) (u : ∀ i ∈ X, i ≠ j → p i + p j = r i + r j) :
    Wedge.Recover.ordinary F p s j X a = Wedge.Recover.ordinary F r s j X a := by
  funext J w b x y
  simp only [Wedge.Recover.ordinary]
  congr 1
  apply propext
  refine and_congr_right fun _ => exists_congr fun i => and_congr_right fun t =>
    and_congr_right fun n => ?_
  rw [u i t n]

namespace Badge
variable (e : Badge α v s p h j X q)
include e

theorem slide (f : Flexible s v) (o : ∀ i, s i % 2 = 1) {t : ℤ}
    (z : ∀ i ∈ X, r i = stretch p j t i)
    (u : ∀ i ∈ X, (h i).2 = (h' i).2 ∨ Pile.Same (h i) (h' i))
    (l : ∀ i ∈ X, (h i).1 = 0 → (h' i).1 = 0)
    (b : ∀ i ∈ X, 0 < (h i).1 → 0 < (h' i).1 ∧ ((h' i).1:ℤ) = (h i).1+t) :
    Badge α v s r h' j X q := by
  have w : (h j).2.1 = (h' j).2.1 := (u j e.shelf.held).elim (congrArg Prod.fst) Pile.Same.height
  have a : v r j (h' j).2.1 X q := by
    rw [← w]
    apply f (e.shelf.real o) e.item
    exact ⟨-t,fun i u v => by rw [z i u,stretch,ite_eq_right (Ne.symm v)];ring⟩
  cases e with
  | leaf g d c i n x =>
    refine .leaf g d (fun i v => l i v (c i v)) i n (x.trans (ordinary_at _ ?_)) a
    intro i u h
    rw [z i u,z j g,stretch,stretch,ite_eq_right (Ne.symm h),ite_eq_left rfl]
    omega
  | @high _ _ _ _ _ d m G g c v y x r k e₀ u₀ a₀ q₀ d₀ t₀ =>
    obtain ⟨l',b'⟩ := b j g (v.trans_eq (y j g).symm)
    refine .high g c l' ?_ ?_ (r.change u) k e₀ u₀ a₀ q₀ d₀ t₀ a
    · intro i h
      have := (b i h (v.trans_eq (y i h).symm)).2
      rw [y _ h] at this
      rw [y _ g] at b'
      omega
    · intro i h
      rw [y j g] at b'
      rw [z i h,stretch,x i h,stretch,stretch]
      split <;> omega

end Badge

end

/-! An inventory of all recorded components. Nonparticipating components need no ID witness. -/
section
variable {k : H}

theorem Badge.move (e : Badge α v s p h j X q) (f : Flexible s v) (o : ∀ i, s i % 2 = 1)
    (a : ∀ i ∈ X, r i = p i) (y : ∀ i ∈ X, Pile.Same (h i) (h' i)) :
    Badge α v s r h' j X q := by
  apply e.slide f o (t:=0) _ (fun i t => Or.inr (y i t))
  · intro i t e;rw [← (y i t).len];exact e
  · intro i t e;rw [← (y i t).len];exact ⟨e,by omega⟩
  · intro i t; simp [a i t,stretch]

def unchecked (F L : Type) [Field F] (n : ℕ) : Inventory F L n := fun _ _ _ _ _ => True
theorem flexible_unchecked : Flexible s (unchecked F L n) := fun _ _ _ => trivial

def Badged (α : Fin n → L → Prop) (v : Inventory F L n) (R : Hubs D H)
    (s p : Fin n → ℤ) (h : Fin n → Pile F) (T : Set H) (Q : H → Tagged F (Fin n) L) :=
  ∀ k ∈ T, Badge α v s p h (R.hub k) {i | R.ofAxis i = k} (Q k)

def Tags (T : Set H) (Q : H → Tagged F (Fin n) L) (P : H → FamilyOut F (Fin n)) :=
  ∀ k ∈ T, forget (Q k) = P k

def Includes (T : Set H) (Q G : H → Tagged F (Fin n) L) :=
  ∀ k ∈ T, ∀ J w b x y, Q k J w b x y → G k J w b x y

theorem Badged.simple (a : Badged α v R s p h T Q) :
    Badged α (unchecked F L n) R s p h T Q :=
  fun k t => (a k t).weaken fun _ _ _ _ _ _ _ _ => trivial

end

end NR53.Phys
