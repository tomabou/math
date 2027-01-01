import FastLDMI.Wave.Lift

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Wave
open Arms Dag TJ TJ.Cull
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {A L J U R Z : Finset I} {φ ψ ξ : I → I} {C : Board I K}
    {ρ η τ : I → K} {i j k p : I}
    {P Q : Script I K} {S : List (Script I K)} {T : List (I × I)}
    {o : Order I} {n : ℕ}

variable {b : Bool} {x : Column I K} {c : K}

variable {s z : State I} {y : Bool} {v : Reply I K}


def scale (b : Bool) (k : I) (v : Reply I K) : K := if b then v.ratio k else 0

def stable (A : Finset I) (s z : State I) :=
  (cells A s).card ≤ (cells A z).card

namespace Turn
variable [DecidableEq K] (e : Turn C A p k s x b y J ψ P v)
include e

theorem unchanged (d : stable A s (result k J ψ v)) (n : i ∈ A) :
    ψ i = s.rep i := by
  have h : cells A (result k J ψ v) = cells A s :=
    eq_of_subset_of_card_le e.subset d
  have u := (mem_roots.mp (e.start.zero.paint.fixed _ n)).1
  have r := e.start.root n
  rw [←h] at r
  exact (e.rep n).symm.trans (mem_roots.mp ((mem_union.mp r).resolve_right
    (fun o => (mem_sdiff.mp o).2 u))).2

theorem one (d : stable A s (result k J ψ v)) (m : y = true) :
    ∃ u, v.keep = [u] := by
  have h := e.cull.sub.length_le
  rw [Script.length_deck] at h
  have z := e.charge.1
  unfold stable at d
  have w := e.visible m
  cases r : v.keep with
  | nil => contradiction
  | cons j a =>
    cases a with
    | nil => exact ⟨j,rfl⟩
    | cons a t => rw [r,List.length_cons,List.length_cons] at h;omega

theorem base (m : y = true) {u} (a : v.keep = [u]) :
    u.2.f.val (next k 0 1) ≠ 0 := by
  intro y'
  have h := e.constrain (ρ := 0) (c := 1) (fun _ _ _ => rfl)
    (by simp [Good,m]) (by simp [a,QuietList,y'])
  simp at h

/-- On the live input space a regular event is exactly one shear. -/
theorem form (m : y = true) {u : Label I K} (a : v.keep = [u])
    (h : Fits A s ρ) (c : K) :
    u.2.f.val (next k ρ c) =
      (c - scale b k v * ρ (ψ p)) * u.2.f.val (next k 0 1) := by
  let w := u.2.f.val (next k 0 1)
  let d := u.2.f.val (next k ρ c) / w
  have n : w ≠ 0 := e.base m a
  have eq : next k ρ (c - d) = (1:K) • next k ρ c + (-d) • next k 0 1 := by
    ext i;by_cases o : i = k
    · subst i;simp [next,sub_eq_add_neg]
    simp [next,o]
  have z : QuietList (next k ρ (c-d)) v.keep := by
    rw [a];rintro j y
    rw [List.mem_singleton] at y
    subst j
    rw [eq,Term.linear,one_mul,neg_mul,←sub_eq_add_neg]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ n).symm
  have y := e.constrain h (by simp [Good,m]) z
  have u' : c - scale b k v * ρ (ψ p) = d := by rw [scale,←y];ring
  rw [u']
  exact (div_mul_cancel₀ _ n).symm

end Turn


end
end FastLDMI.Wave
