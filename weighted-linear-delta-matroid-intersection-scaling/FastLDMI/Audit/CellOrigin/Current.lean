import FastLDMI.Audit.CellOrigin.Summit
import FastLDMI.Summit.Series

/-!
# Applicability to the installed exchange, including its reserve
-/

open LDMI Matrix
namespace FastLDMI.Audit.CellOrigin
open Arbor Unroll Tier Tier.Install Pulse

noncomputable section
variable {V K A : Type} [DecidableEq V] [Field K] {k m : ℕ}

namespace Isolated

open Polar LDMI.Check Global Global.Marked
variable [DecidableEq K] {i N u : ℕ}

theorem exchange (kern : MM.Kernels) {data : Label m i}
    (h : Geometry m i N u data) (X : Store (Point m i) K)
    (G : Square (Term m i) (Fin i) K) (B : Mat (Point m i) K) (l : Finset (Term m i))
    (p : Pay (Term m i) (Fin i)) (A : Mat (Point m i) K)
    (t : Finset (Term m i)) (d : Finset (Fin i)) (q : Pay (Term m i) (Fin i)) :
    Fits (pivot kern (Global.both m i) data.M (largeLimit N) h.size.pos X G B l p A t d q)
      ((Summit.positive kern K m i N u data h).exchange X G B l p A t d q) :=
  pivot_fits _ _ _ _ _ _ _ _ _ _ _ _ _ _ (dimension m i h.room)

variable {T I : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]

omit [DecidableEq K] in
/-- The original reserve and original tariff are unchanged by substitution. -/
theorem Fits.reserve {r : Trace (Marked.State T I K)} {p : Pulse (Marked.State T I K)}
    (h : Fits r p) {M R τ c : ℕ} {X : Store (Axes T I) K}
    {Q : Chart T I K} {J : Square T I K} (a : Paid M R τ X Q J p c) :
    r.val.2 = table Q J ∧ Tier.Normal (allRows T I) .empty All r.val.1 ∧
    Global.Shift M X r.val.1 0 ∧
    r.time + charge M R τ r.val.1 ≤ charge M R τ X + c := by
  rw [h.1]
  exact ⟨a.matrix,a.normal,a.shift,(Nat.add_le_add_right h.2 _).trans a.elapsed⟩

end Isolated

end
end FastLDMI.Audit.CellOrigin
