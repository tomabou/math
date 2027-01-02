import NR15.Root.HighSlack
import NR15.Root.HighComponent

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Halo
open Matrix NR53.Skew NR53.Skew.Hubs
variable {F I K U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {B : Matrix I I F} {c : I → F}
  {E : R.Resolution} {g : Guide E} {b t : ℕ}
  {a : Halo I K} {i j : I} {p : I → ℤ} {u : ℤ}

structure Sound (a : Halo I K) (b : ℕ) (R : Hubs D H) (B : Matrix I I F)
    (c : I → F) (p : I → ℤ) : Prop where
  cluster : ∀ i j, R.ofAxis i = R.ofAxis j → a.color b i = a.color b j
  tariff : ∀ i j, B i j ≠ 0 → a.toll b i j ≤ p i + p j
  tip : ∀ i, c i ≠ 0 → b ≤ a.level i

namespace Sound
variable (m : a.Sound b R B c p) (s : Scene R B c p u)
include m s

theorem frozen : Paint.Constant R (a.color b) := by
  refine ⟨m.cluster,?_⟩
  intro i j h
  rw [s.edge] at h
  split at h
  next e => exact ((a.zero).mp ((m.tariff i j h).trans_eq e)).symm
  exact (h rfl).elim

theorem active (g : Guide E) (e : ¬E.dark (R.ofAxis i)) : b ≤ a.level i := by
  obtain ⟨j,h,d⟩ := (m.frozen s).live g e
  rw [s.source] at h
  split at h
  · exact a.rem_eq d (m.tip _ h)
  exact (h rfl).elim

theorem same (g : Guide E) (h : g.vec i j ≠ 0) : a.color b i = a.color b j :=
  (m.frozen s).shared (E:=E) (by by_contra n;exact h (g.on_block i _ n))

theorem source (g : Guide E) (h : c ⬝ᵥ g.vec i ≠ 0) : b ≤ a.level i := by
  by_contra k
  apply h
  apply sum_eq_zero
  intro j _
  by_cases u : g.vec i j = 0
  · rw [u,mul_zero]
  have z : c j = 0 := by
    by_contra q; exact k (a.rem_eq (m.same s g u).symm (m.tip _ q))
  rw [z,zero_mul]

theorem pull (g : Guide E) (h : g.vec i ⬝ᵥ B *ᵥ g.vec j ≠ 0) : a.toll b i j ≤ p i + p j := by
  by_contra q
  apply h
  rw [compare_form (B:=0) ?_,Matrix.zero_mulVec,dotProduct_zero]
  intro k l e f
  by_contra z
  apply q
  rw [a.congr (m.same s g e),a.symm _ k j,a.congr (m.same s g f),a.symm _ l k,
    ←s.uniform g i k e,←s.uniform g j l f]
  exact m.tariff _ _ z

theorem next (g : Guide E) (v : Alt B) (e : t ≤ b) {l : I → ℕ} (h : g.Safe B c p u l t) :
    a.Sound (b-t) (g.clusters B c v) (g.outside B) (g.pullRow c) (g.advance p t) := by
  refine ⟨?_,?_,fun i q => (Nat.sub_le ..).trans (m.source s g q)⟩
  · intro i j r
    have d : E.together (R.ofAxis i) (R.ofAxis j) :=
      g.group.mp (g.joined.mp (congrArg Subtype.val r))
    exact a.still ((m.frozen s).shared d) (Nat.sub_le ..)
  intro i j w
  rw [Guide.outside,Matrix.of_apply] at w
  split at w
  next q =>
    have l (i) (t : g.velocity i = -1) := m.active s g
      (fun v : E.dark (R.ofAxis i) => g.still v ((g.falls i).mp t))
    have f (i) : -1 ≤ g.velocity i := by have := g.possible i;omega
    have d := a.advance e (l i) (l j) (f i) (f j) (m.pull s g w) (h.2.2 i j q w)
    unfold Guide.advance
    rw [mul_add] at d
    omega
  exact (w rfl).elim
end Sound

end Halo
end NR15.Root.High
