import NR53.LadderPosted
import NR53.ProjectIdentity
import NR53.LadderOpening

/-! The ideal graded system reads an old passive vector by the old contact row. Earlier contacts can therefore be taken from the left endpoint of the positive interval. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {i j : I} {k l : H}
  {V G : Type} [Fintype V] {C : Family F I V} {S : Hubs C G}
  {g : Guide E}
  {B : Matrix I I F} {c : I → F} {p : I → ℤ} {u : ℤ} {t : ℕ}
open Wedge
variable {J H' : Type} [Fintype J] {T : Family F I J} {Y : Hubs T H'}
  {x y z : I → F}
namespace EndTime
open Wedge.Ladder
variable (h : EndTime g S B c p u t)
  {r : I → ℕ} {m n : ℕ} {P : Finset J} {q : Opening Y S} {f : H' → G}

section

omit [Fintype V] [Fintype J] in
theorem silent_test (a : g.Passive y) (v : Active g.active z) :
    z ⬝ᵥ y = 0 := by rw [← show restrictAxes g.active z = z by
                            ext i
                            by_cases h : g.active i
                            · simp [restrictAxes,h]
                            · simp [restrictAxes,h,show z i = 0 from by_contra (fun d => h (v _ d))],
                          ← restrict_dot,a.zero,dotProduct_zero]

include h

theorem graded_axis (a : g.Passive y) (i : I) :
    ((leading C g.sign 1).B *ᵥ y) i =
      if g.active i then (g.outside D.B *ᵥ y) i else 0 := by
  change (leading C g.sign 1).B i ⬝ᵥ y = _
  by_cases v : g.active i
  · rw [ite_eq_left v]
    apply sum_congr rfl
    intro j _
    by_cases w : y j = 0
    · simp [w]
    rw [leading_edge,h.old_edge (a j w),ite_eq_left v,Guide.sign,Guide.sign,
      (g.falls i).mpr v,a j w]
    simp
  rw [ite_eq_right v]
  apply sum_eq_zero
  intro j _
  by_cases w : y j = 0
  · simp [w]
  rw [leading_edge,h.old_edge (a j w),ite_eq_right v,ite_self,zero_mul]

theorem graded_signal (a : g.Passive y) :
    Active g.active ((leading C g.sign 1).B *ᵥ y) := by
  intro i e
  by_contra v
  rw [h.graded_axis a,ite_eq_right v] at e
  contradiction

theorem graded_input (a : g.Passive y) :
    (leading C g.sign 1).c ⬝ᵥ y = g.pullRow D.c ⬝ᵥ y := by
  apply sum_congr rfl
  intro j _
  by_cases e : y j = 0
  · simp [e]
  simp [leading,Guide.sign,a j e,h.old_input (a j e)]

end

/-! Use the old parent, which may be the source, to discharge the predecessor condition of the triangular argument. Within a part the old ranks may be interleaved with those of other parts. -/
section

def FromLeft (g : Guide E) (r : I → ℕ) (m : ℕ) (z : I → F) :=
  z = g.pullRow D.c ∨ ∃ l, g.active l ∧ r l < m ∧ z = g.outside D.B l

def Ranked (g : Guide E) (r : I → ℕ) :=
  ∀ i, g.active i → ∃ j m z, g.point j = g.point i ∧ g.velocity j = 1 ∧
    (∀ l, g.active l → g.point l = g.point i → m ≤ r l) ∧ FromLeft g r m z ∧ z j ≠ 0

def Prepared (g : Guide E) (q : Opening Y S) (f : H' → G)
    (r : I → ℕ) (n : ℕ) (P : Finset J) :=
  ∀ i, g.active i → r i < n → ∃ (m : ℕ) (z b : I → F),
    (∀ l, g.active l → g.point l = g.point i → m ≤ r l) ∧ FromLeft g r m z ∧
    g.Passive b ∧ z ⬝ᵥ b ≠ 0 ∧
    basisElt F i * gen F b ∈ Submodule.span F (ideal (R:=Y) q f P g.sign (S.ofAxis i))

include h
theorem usable (a : g.Passive y) (d : FromLeft g r m z) (e : z ⬝ᵥ y ≠ 0) :
    (leading C g.sign 1).c ⬝ᵥ y ≠ 0 ∨ (Active g.active ((leading C g.sign 1).B *ᵥ y) ∧
      Prior g.active r m ((leading C g.sign 1).B *ᵥ y)) := by
  rcases d with rfl|⟨l,b,t,rfl⟩
  · exact .inl (by rwa [h.graded_input a])
  exact .inr ⟨h.graded_signal a,l,b,t,by rw [h.graded_axis a,ite_eq_left b];exact e⟩

theorem ladder (par : ∀ i, f (Y.ofAxis i) = S.ofAxis i)
    (src : q.adj C.c = T.c) (a : Prepared g q f r n P) :
    Prefix (R:=Y) q f P g.sign 1 g.active r n := by
  refine ⟨par,src,h.balanced,fun i v => by simp [Guide.sign,(g.falls i).mpr v],?_⟩
  intro i d l
  obtain ⟨m,z,b,u,r,y,t,w⟩ := a i d l
  refine ⟨m,b,u i d rfl,?_,fun _ e => silent_test y e,w,h.usable y r t⟩
  rintro ⟨j,p,k,v⟩
  exact k.not_ge (u j p ((h.group _ _).mp v))

end

end EndTime

end NR53.Skew.Hubs
