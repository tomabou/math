import FastLDMI.Global.Finder.Variation

/-! # Splitting a charged chain affects only one claim -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
noncomputable section

namespace Inventory
variable {A X : Type} {l t u v : List A} {d : List A → ℕ} 
    {M R L a n x y f h c : ℕ}

variable (p : Peak d)
include p

theorem Claim.cut (q : Claim d c l x) (e : l = u++v) :
    x ≤ variation d c u + variation d c v + c := by
  induction q generalizing u v with
  | one l =>
    rw [e]
    have := p.split u v
    have := over p c u
    have := over p c v
    omega
  | @add l t a b g k ih jh =>
    rcases List.append_eq_append_iff.mp e with ⟨r,rfl,rfl⟩|⟨r,rfl,rfl⟩
    · have := jh (u := r) (v := v) rfl
      have := Claim.le p g
      have := accrue p c l r
      omega
    have := ih (u := u) (v := r) rfl
    have := Claim.le p k
    have := accrue p c r t
    omega

theorem chop (c : ℕ) (l t : List A) :
    variation d c (l++t) ≤ variation d c l + variation d c t + c :=
  Claim.cut p (exists_claim p c _) rfl

theorem segment (c : ℕ) (l t u : List A) :
    variation d c t ≤ variation d c (l++t++u) := by
  have := accrue p c l t
  have := accrue p c (l++t) u
  omega

theorem partition (c : ℕ) (v : List (List A)) :
    (v.map (variation d c)).sum ≤ variation d c v.flatten := by
  induction v with
  | nil => simp
  | cons u v ih =>
    simp only [List.map_cons,List.sum_cons,List.flatten_cons]
    exact (Nat.add_le_add_left ih _).trans (accrue p c u _)

def weighted (w : A → ℕ) (l : List A) := (l.map w).sum

def Crosses (d : List A → ℕ) (c L R : ℕ) (w : A → ℕ) (l : List A) :=
  ∀ t, t <:+: l → L*(d t-c) ≤ R*weighted w t

variable {w : A → ℕ}

omit p in
theorem Claim.funded (q : Claim d c l x) (e : Crosses d c L R w l) :
    L*x ≤ R*weighted w l := by
  induction q with
  | one l => exact e l List.infix_rfl
  | @add l t a b g k ih jh =>
    have x := ih (fun u m => e u (m.trans (List.infix_append_left)))
    have y := jh (fun u m => e u (m.trans (List.infix_append_right)))
    rw [mul_add,weighted,List.map_append,List.sum_append,mul_add]
    exact Nat.add_le_add x y

theorem paid (e : Crosses d c L R w l) :
    L*variation d c l ≤ R*weighted w l :=
  Claim.funded (exists_claim p c l) e

end Inventory

end
end FastLDMI.Global.Finder
