import FastLDMI.Window.Weak.Spec
import FastLDMI.Window.Flight.Travel

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Tier
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {n m b κ : ℕ} {θ c : ℤ} {x y : Store V K} {P : Book V K} {Y : Bin V K}
  {L M : Polar.Change V K} {t : Finset V} {g : V → V} {A : Matrix V V K}

namespace Weak
open Patch Conform Tier.Sectional Total
variable {z : Store V K} {i j h : V} {W : Polar.Change V K}
  {B X : Matrix V V K} {R : V → Prop} {D : Decision V K}
  {u : ℤ} {s : Scan.State (Polar.H V) K} {a d N : ℕ} {F : Finset V}
  {v : Axis V} {β : MM.Bank} {ε γ : ℝ}

theorem filtered {q p r : V → ℤ}
    (h : Respects p (fun i => q i + a) A)
    (k : Respects r (fun i => p i + b) B) :
    Respects r (fun i => q i + (a+b : ℕ)) (B*A) := by
  intro i j z
  rw [Matrix.mul_apply] at z
  obtain ⟨s,_,v⟩ := exists_ne_zero_of_sum_ne_zero z
  have x := h (right_ne_zero_of_mul v)
  have y := k (left_ne_zero_of_mul v)
  dsimp only at x y ⊢
  omega

theorem Effect.start (P : Book V K) (x : Store V K) (L : Polar.Change V K)
    (g : V → V) (t : Finset V) : Effect P x x L L g t 0 1 := by
  refine ⟨by simp,by simp,?_,?_,LocalTo.one _,?_,?_,fun _ _ _ => rfl,
    fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ => rfl,
    fun _ _ _ => rfl⟩
  · simpa using Respects.one (K:=K) x.q
  · simpa using Respects.one (K:=K) x.q
  · simp only [inv_one];exact LocalTo.one _
  simp

theorem Effect.join (p : Effect P x y L M g t a A) (q : Effect P y z M W g t b B) :
    Effect P x z L W g t (a+b) (B*A) := by
  refine ⟨?_,?_,filtered p.forward q.forward,?_,q.loc.mul p.loc,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [q.total,p.total,← Matrix.mul_assoc,basis_mul]
  · rw [det_mul];exact q.unit.mul p.unit
  · rw [Matrix.mul_inv_rev,Nat.add_comm];exact filtered q.back p.back
  · rw [Matrix.mul_inv_rev];exact p.rev.mul q.rev
  · intro i h;rw [q.low i h,p.low i h];omega
  · intro i h e;rw [q.other i h e,p.other i h e]
  · intro i h j
    simp [Matrix.mul_apply,q.row i h,Matrix.one_apply,p.row i h]
  · intro i h j
    simp [Matrix.mul_apply,p.col i h,Matrix.one_apply,q.col i h]
  · intro i h;rw [q.price i h,p.price i h]
  · intro i h;rw [q.root i h,p.root i h]
  · intro i h e;rw [q.stay i h ((p.root i h).trans e),p.stay i h e]
  intro i h j;rw [q.base i h,p.base i h]

end Weak

end
end FastLDMI.Gliding
