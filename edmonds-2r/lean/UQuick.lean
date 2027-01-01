import UPad
import UTinyNetwork

/-!
# Early vanishing checks for a masked transfer

The empty support requires no arithmetic. A second sufficient test checks
each direct term and both columns of each visible transition against the
output row of its destination block. If all contractions vanish, applying
the output to the defining equation v = X(b + Cv) gives zero. A failed
shortcut leaves the decision to the full solver.
-/
set_option autoImplicit false
open Fintype
namespace SymbolicRank.Uniform
variable {I F : Type}

namespace Job

def blank (S : Mask I) [Ix I] : Job Bool :=
  every fun i => pure (!S i)

def quickDot (r : Network I) (i : I) (v : I × Bool → Slot) : Job Bool := do
  let a ← tinyDot (r.out (i,false)) (r.out (i,true)) (v (i,false)) (v (i,true))
  isZero a

variable [Ix I]

def quickDirect (r : Network I) (S : Mask I) : Job Bool :=
  every fun i => if S i then quickDot r i r.inp else pure true

def quickRows (r : Network I) (S : Mask I) : Job Bool :=
  every fun a : I × (I × Bool) =>
    if S a.1 && S a.2.1 then quickDot r a.1 (fun i => r.coeff i a.2) else pure true

def quick (r : Network I) (S : Mask I) : Job Bool := do
  let empty ← blank S
  if empty then return true
  let direct ← quickDirect r S
  if direct then quickRows r S else return false

end Job

variable [Field F] {p : Net I F} {S : Mask I}

theorem vacant (h : ∀ i, ¬ inside S i) : ¬ p.N (inside S) := by
  rintro ⟨x,on,_,nz⟩
  have z : x = 0 := funext fun i => on i (h i)
  exact nz (z ▸ p.h_zero)

variable [DecidableEq I]

private theorem direct_dot (p : Net I F) (i : I) (v : Space I F) :
    netA p (i,false) * entryV v (i,false) + netA p (i,true) * entryV v (i,true) =
      p.row i (v i) := by
  change p.row i (e F) * (v i).1 + p.row i (f F) * (v i).2 = _
  conv_rhs => rw [coordinates (v i)]
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm (v i).1,mul_comm (v i).2]

private theorem row_vanish [Fintype I]
    (direct : ∀ i, inside S i → p.row i (p.b i) = 0)
    (rows : ∀ a : I × (I × Bool), inside S a.1 ∧ inside S a.2.1 →
      p.row a.1 (p.C (coordV F a.2) a.1) = 0) : ¬ p.N (inside S) := by
  rintro ⟨x,on,ok,nz⟩
  apply nz
  rw [Net.h,Net.a_expand]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : inside S i
  · let d := p.row i ∘ₗ pr i ∘ₗ p.C
    have h : p.row i (p.C (p.R x p.b) i) = 0 := by
      change d (p.R x p.b) = 0
      rw [at_coordV d]
      apply Finset.sum_eq_zero
      rintro ⟨j,k⟩ _
      by_cases hj : inside S j
      · exact mul_eq_zero_of_left (rows (i,j,k) ⟨hi,hj⟩) _
      · have z := Net.R_support ok p.b (on j hj)
        simp [entryV,z]
    rw [Net.R_solve ok p.b,X_apply,Pi.add_apply,map_smul,map_add,direct i hi,h,
      add_zero,smul_zero]
  · rw [Net.R_support ok p.b (on i hi),map_zero]

namespace Checks
variable [Height F] [DecidableEq F] {s : Tape F} {r : Network I} {b : ℕ}

theorem quickDot (hp : s.Net r p b) {v : Space I F} {z : I × Bool → Slot}
    (hv : s.Vec z (entryV v) b) (i : I) :
    Checks s (Job.quickDot r i z) 22 (10*b+10) (fun _ a => a = true ↔ p.row i (v i) = 0) := by
  unfold Job.quickDot
  refine (tinyDot (hp.out (i,false)) (hp.out (i,true)) (hv (i,false)) (hv (i,true))).bind'
    (d := 4) le_rfl (by omega) ?_
  exact fun _ _ _ val => isZero (val.congr (direct_dot p i v)) _

variable [Ix I] [Fintype I]

omit [DecidableEq I] in
theorem blank (S : Mask I) (s : Tape F) (H : ℕ) :
    Checks s (Job.blank S) (card I * 12+2) H (fun _ a => a = true ↔ ∀ i, ¬ inside S i) := by
  unfold Job.blank
  refine every (c := 0) ?_
  intro i _ _
  exact .done (by simp [inside])

theorem quickDirect (hp : s.Net r p b) (S : Mask I) :
    Checks s (Job.quickDirect r S) (card I * 34+2) (10*b+10)
      (fun _ a => a = true ↔ ∀ i, inside S i → p.row i (p.b i) = 0) := by
  unfold Job.quickDirect
  refine every (c := 22) ?_
  intro i t st
  by_cases e : S i = true
  · simp only [inside,e,true_implies]
    exact quickDot (hp.use st) (hp.inp.use st) i
  · rw [if_neg e]
    exact .done (iff_of_true rfl (fun h => (e h).elim))

theorem quickRows (hp : s.Net r p b) (S : Mask I) :
    Checks s (Job.quickRows r S) (card (I × (I × Bool)) * 34+2) (10*b+10)
      (fun _ t => t = true ↔ ∀ a : I × (I × Bool), inside S a.1 ∧ inside S a.2.1 →
        p.row a.1 (p.C (coordV F a.2) a.1) = 0) := by
  unfold Job.quickRows
  refine every (c := 22) ?_
  intro a t st
  simp only [Bool.and_eq_true,inside]
  split
  · rename_i e
    have hv : t.Vec (fun i => r.coeff i a.2) (entryV (p.C (coordV F a.2))) b :=
      fun i => (hp.coeff i a.2).use st
    refine (quickDot (hp.use st) hv a.1).map ?_
    exact fun _ _ _ v => ⟨fun b _ => v.mp b,fun h => v.mpr (h e)⟩
  · rename_i e
    exact .done (iff_of_true rfl (fun h => (e h).elim))

theorem quick (hp : s.Net r p b) (S : Mask I) :
    Checks s (Job.quick r S) (10^4*(card I+1)^2) (10*b+10)
      (fun _ a => a = true → ¬ p.N (inside S)) := by
  unfold Job.quick
  refine (blank S s (10*b+10)).bind'
    (d := (card I*34+2) + (card (I × (I × Bool))*34+2)) ?_ le_rfl ?_
  · simp only [card_prod,card_bool]
    ring_nf
    omega
  rintro t st (_|_) empty
  · refine (quickDirect (hp.use st) S).bind' (d := card (I × (I × Bool))*34+2)
      le_rfl le_rfl ?_
    rintro u tu (_|_) direct
    · exact .done (fun h => (Bool.false_ne_true h).elim)
    · refine (quickRows (hp.use (st.trans tu)) S).map ?_
      exact fun _ _ _ rows ha => row_vanish (direct.mp rfl) (rows.mp ha)
  · exact .done (fun _ => vacant (empty.mp rfl))

end Checks
end SymbolicRank.Uniform
