import FastLDMI.Window.Transmission

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {A : Matrix V V K} {H : (V → K) → Prop} {S U : Finset V}
  {c f g b u v : V → K} {x y : K}

/-! # One local alternating response from a two-row test -/

structure Beacon (A : Matrix V V K) (S : Finset V) (f g b : V → K) : Prop where
  test : Wires A S f g
  pos : Supp S b
  dark : f ⬝ᵥ b = 0
  signal : g ⬝ᵥ b = 1
  free : ∀ z, Supp S z → f ⬝ᵥ z = 0 → z ⬝ᵥ A *ᵥ b = 0

namespace Beacon
variable (q : Beacon A S f g b)
include q

omit [DecidableEq V] in
theorem exposed : ∃ z, Supp S z ∧ f ⬝ᵥ z ≠ 0 := by
  by_contra! bad
  have r := q.test 0 1 0 (by intro i _; rfl) (dotProduct_zero _) (dotProduct_zero _)
    (by intro z m; simp [bad z m])
  exact one_ne_zero r.2.1

omit [DecidableEq V] in
theorem link (cold : ∀ z, Supp S z → f ⬝ᵥ z = 0 → H z) : Link A H S f b := by
  refine ⟨q.exposed,q.pos,q.dark,cold,q.free,?_⟩
  intro u p a e
  let t := g ⬝ᵥ u
  have z := sub_supp p q.pos t
  obtain ⟨v,r⟩ := complement (A := A) (u := u - t • b) q.exposed (by
    intro w m f'
    rw [mulVec_sub,mulVec_smul,dotProduct_sub,dotProduct_smul,e _ m f',
      q.free _ m f',smul_zero,sub_zero])
  have y := q.test _ v 0 z
    (by rw [dotProduct_sub,dotProduct_smul,q.dark,a,smul_zero,sub_zero])
    (by rw [dotProduct_sub,dotProduct_smul,q.signal,smul_eq_mul,mul_one,sub_self])
    (fun w m => by rw [r w m,zero_mul,add_zero])
  exact ⟨t,sub_eq_zero.mp y.1⟩

end Beacon

end
end FastLDMI.Gliding
