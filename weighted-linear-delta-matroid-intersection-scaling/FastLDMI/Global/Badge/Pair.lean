import FastLDMI.Global.Badge.Base

/-! # The two-slot real basis operation -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Badge
open Polar Bundle Arms Arbor Finder
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C : V → Prop} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {u : Record U K} {w : Record W K}
    {X Y : Info V K} {heads : Heads (NamesAt x e)}

def disc (L : Matrix V V K) (i j : V) := L i i * L j j - L i j * L j i

def raw (L : Matrix V V K) (i j : V) (z : V → K) :=
  (L j j * z i - L j i * z j) / disc L i j

def dual (L : Matrix V V K) (i j y : V) := raw L i j ((1 : Matrix V V K).col y)

theorem disc_symm (L : Matrix V V K) (i j : V) : disc L i j = disc L j i := by
  unfold disc; ring

theorem disc_ne (y : k ≠ b) (f : ({k,b} : Finset U) = univ)
    {J : Matrix U U K} (a : IsUnit J.det) : disc J k b ≠ 0 := by
  intro n
  have u : ∀ i, i = k ∨ i = b := by
    intro i; simpa using (show i ∈ ({k,b} : Finset U) from f ▸ mem_univ _)
  let z : U → K := fun i => if i = k then J b b else - J b k
  have h : J *ᵥ z = 0 := by
    funext i
    rw [mulVec,dotProduct,← f,sum_pair y]
    rcases u i with m|m
    · simpa [m,z,Ne.symm y,disc,sub_eq_add_neg] using n
    simp [m,z,Ne.symm y,mul_comm]
  have j := unit_iff.mp a z h
  have p : J b b = 0 := by simpa [z] using congrFun j k
  have r : J b k = 0 := by simpa [z,Ne.symm y] using congrFun j b
  have m := congrFun (congrFun (mul_nonsing_inv _ a) b) b
  rw [mul_apply,← f,sum_pair y,p,r] at m
  simp at m

theorem raw_inverse (n : disc L i j ≠ 0) (p : i ≠ j) :
    dual L i j i * L i i + dual L i j j * L i j = 1 ∧
    dual L i j i * L j i + dual L i j j * L j j = 0 := by
  simp [dual,raw,Matrix.col,Matrix.one_apply,p,Ne.symm p]
  constructor <;> field_simp <;> unfold disc <;> ring

end
end FastLDMI.Global.Badge
