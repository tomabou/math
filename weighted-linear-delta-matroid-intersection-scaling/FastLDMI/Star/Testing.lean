import FastLDMI.Star.Probe
import FastLDMI.Star.Generic

/-!
# The optional-pair test over the input field

No rational functions are needed to run a search. They serve here
to characterize exactly when a family of input-field tests passes.
-/

open Matrix LDMI Finset
open scoped Matrix
namespace FastLDMI.Star
variable {V T K F : Type} [Fintype V] [DecidableEq V] [Field K] [Field F]
  {hub : V → V} {B : Square V K} {c u : V → K}

def Pass (hub : V → V) (B : Square V K) (c u : V → K) : Prop :=
  ∃ d, Complete (duplicate hub B c u) d

theorem reg_map [Fintype T] [DecidableEq T] {A : Mat T K}
    (f : K →+* F) (a : Alt A) (s : Finset T) :
    Reg (fun i j => f (A i j)) s ↔ Reg A s := by
  have b : Alt (fun i j => f (A i j)) := by
    constructor
    · intro i; simp [a.diag]
    · intro i j; simp only [a.skew i j,map_neg]
  rw [Pf.regular_iff b,Pf.regular_iff a,← Pf.pf_map f a]
  exact not_congr (map_eq_zero_iff f f.injective)

namespace Generic
noncomputable section
def vec (v : V → K) := fun i => incl V K (v i)

omit [Fintype V] in
theorem X_ne_zero (K : Type) [Field K] (i : V) : X K i ≠ 0 := by
  intro h
  have e := diff_X (K := K) i i
  rw [h,map_zero,if_pos rfl] at e
  exact zero_ne_one e

omit [Fintype V] in
theorem free {I : Type} (A : Mat (Axes I V) K) :
    Independent (fun i j => incl V K (A i j)) (fun i => (X K i)⁻¹) diff := by
  refine ⟨fun _ _ _ => diff_const _ _,?_,?_⟩
  · intro i e
    have h := (diff i).prod (X K i) (X K i)⁻¹
    rw [mul_inv_cancel₀ (X_ne_zero K i),Differential.one,diff_X,if_pos rfl,e,
      mul_zero,add_zero,one_mul] at h
    exact (inv_ne_zero (X_ne_zero K i)) h.symm
  · intro i j ne
    have h := (diff i).prod (X K j) (X K j)⁻¹
    rw [mul_inv_cancel₀ (X_ne_zero K j),Differential.one,diff_X,if_neg ne,zero_mul,zero_add] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (X_ne_zero K j)

theorem duplicate_map (hub : V → V) (B : Square V K) (c u : V → K) :
    duplicate hub ((incl V K).mapMatrix B) (vec c) (vec u) =
      fun i j => incl V K (duplicate hub B c u i j) := by
  funext i j
  rcases i with (_|_)|i <;> rcases j with (_|_)|j <;>
    simp [duplicate,map_cell,target,vec]

theorem pass_iff (fix : ∀ i, hub (hub i) = hub i) (alt : Alt B) (c u : V → K) :
    Pass hub B c u ↔ vec u ⬝ᵥ (build fix alt c).w ≠ 0 := by
  have g := duplicate_alt hub alt c u
  have a := duplicate_alt hub (alt_lift alt) (vec c) (vec u)
  rw [duplicate_map] at a
  have t : axes (univ : Finset Bool) (univ : Finset V) = univ := by
    ext x; rcases x with _|(_|_) <;> simp
  rw [← System.test_iff (S := build fix alt c) (u := vec u) (X_ne_zero K)]
  change _ ↔ Reg (shifted (duplicate hub ((incl V K).mapMatrix B) (vec c) (vec u)) univ
    (fun i => (X K i)⁻¹)) univ
  rw [duplicate_map,← t,all_optional diff a (free _)]
  simp only [Pass,Complete,reg_map _ g]

theorem witness (fix : ∀ i, hub (hub i) = hub i) (alt : Alt B) (c u : V → K) :
    Pass hub B c u ↔ ∃ v, (build fix alt c).Reach v ∧ vec u ⬝ᵥ v ≠ 0 := by
  rw [pass_iff fix alt]
  refine ⟨fun h => ⟨_,System.Reach.output (blocks fix alt c) (parameters fix alt c),h⟩,?_⟩
  rintro ⟨v,h,nz⟩ bad
  exact nz (h.lower (parameters fix alt c) (constant fix alt c u) bad)

end
end Generic
end FastLDMI.Star
