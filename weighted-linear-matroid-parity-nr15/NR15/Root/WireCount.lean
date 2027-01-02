import NR15.Root.ScriptNormal
import NR15.Flag.OrderedLinear

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


namespace Symbol
open NR15.DP Finset
variable {V R X Y P Q U₀ N : Finset ℕ}
    {A B : Columns F} {a b c d : Col F} {i j k n : ℕ} {r : F}

variable {u v w : ℕ → ℕ}

variable {L M : Log F} {t : Tag F} {e : Hint F} {S₀ : Option (Finset ℕ)}

variable {Z Z' Z₀ : Finset ℕ} {p : ℕ → Prop} {out : ℕ → Finset ℕ}

variable {H₀ : Log F} {D₀ W : Finset ℕ} {l : ℕ}

namespace Sheet
variable {x y z x₀ x₁ x₂ : Sheet F}

variable {D : Finset ℕ}

variable {J : Net.Plan} {η : ℕ → Finset I}

variable {f p₀ : I → F} {ρ : I → ℕ}
  {W₀ : Stages I F} {a₀ : Sequence I F} {v₀ : ℕ → I → F}

theorem Issued.size (g : Issued X D x) : x.potential = x.lead.card + D.card := by
  simp [potential,g.live]

theorem Script.upper (g : Issued X D x) (s : Script X D x J y L)
    (n : x.named.Nonempty) : L.length+1 ≤ x.lead.card + D.card := by
  have b := s.trace.cost.1
  rw [g.size] at b
  have t : y.lead.Nonempty := (n.mono s.grow.ext.sub).image _
  have q := card_pos.mpr t
  unfold potential at b
  omega

open Module
theorem lower_bound (s : DNS.Spine.Stars K h)
    (a : Saturated K h f) (c : End univ f p₀) (n : Normal K h univ f ρ a₀) :
    Fintype.card I ≤ a₀.length + 1 := by
  have t := NR15.Flag.Ordered.TF.top s a c n
  have g := finrank_le_of_span_eq_top (top_unique t)
  simpa [finrank_pi] using g

theorem Prepared.length (p : Prepared K f W₀ x R V X D v₀ η J)
    (s : Script X D x J y L) (w : DNS.Spine.Stars K h)
    (e : Placement K h ρ univ W₀) (m : Saturated K h f)
    (c : End univ f p₀) (q : x.named.Nonempty)
    (b : x.lead.card + D.card ≤ Fintype.card I) :
    (sequence x y v₀ η L).length + 1 = Fintype.card I := by
  have n := p.normal s w e m
  refine le_antisymm ?_ (lower_bound w m c n)
  simpa [sequence] using (s.upper p.issued q).trans b

end Sheet
end Symbol
end NR15.Root.Flag
