import FastLDMI.Global.Finder.Count

/-! # Online reserve for repeated layers of a directed chain -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
noncomputable section

namespace Inventory
variable {A X : Type} {l t u v : List A} {d : List A → ℕ} 
    {M R L a n x y f h c : ℕ}

/-- Peak number of covering layers along any one continuing column of an interval.
The distinguished column is allowed to vary with the interval. -/
structure Peak (d : List A → ℕ) : Prop where
  cap : ∀ l, d l ≤ l.length
  split : ∀ l t, d (l++t) ≤ d l + d t

/-- An arbitrary binary interval decomposition, charged only for the
number of hits beyond the absolute boundary allowance. -/
inductive Claim (d : List A → ℕ) (c : ℕ) : List A → ℕ → Prop
  | one (l : List A) : Claim d c l (d l - c)
  | add {l t x y} : Claim d c l x → Claim d c t y → Claim d c (l++t) (x+y)

def variation (d : List A → ℕ) (c : ℕ) (l : List A) :=
  sSup {x | Claim d c l x}

variable (p : Peak d)
include p

theorem Claim.cap (q : Claim d c l x) : x ≤ l.length := by
  induction q with
  | one l => exact (Nat.sub_le ..).trans (p.cap _)
  | add _ _ a b => rw [List.length_append]; exact Nat.add_le_add a b

theorem exists_claim (c : ℕ) (l : List A) : Claim d c l (variation d c l) :=
  Nat.sSup_mem (show Set.Nonempty {x | Claim d c l x} from ⟨_,.one _⟩)
    ⟨l.length,fun _ q => Claim.cap p q⟩

theorem Claim.le (q : Claim d c l x) : x ≤ variation d c l :=
  le_csSup (show BddAbove {x | Claim d c l x} from ⟨_,fun _ q => Claim.cap p q⟩) q

theorem bounded (c : ℕ) (l : List A) : variation d c l ≤ l.length :=
  Claim.cap p (exists_claim p c l)

theorem over (c : ℕ) (l : List A) : d l ≤ c + variation d c l := by
  have := Claim.le p (Claim.one (c := c) l)
  omega

theorem accrue (c : ℕ) (l t : List A) :
    variation d c l + variation d c t ≤ variation d c (l++t) :=
  Claim.le p (.add (exists_claim p c l) (exists_claim p c t))

end Inventory

end
end FastLDMI.Global.Finder
