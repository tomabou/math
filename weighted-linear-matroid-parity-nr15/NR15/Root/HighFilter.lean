import NR15.Root.HighLights

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Glow
open NR53.Phys NR53.Skew NR53.Front NR53.Wedge
variable {F U H : Type} [Field F] [DecidableEq F] {n p r e v : ℕ} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {d : Gap (Fin n)}
  {z : Depot F} {s : Search.Labels} {a : Mem ℕ}
  {L : Prices r e} {A : Mat F r p} {w : Fin p → ℤ} {B : Selection p} {S : Selection r}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {g : ↥S → Fin n} {G : Locations r e v} {u : Fin v → ℕ}
  {live : Mem Bool} {strength names : Mem ℕ}


variable [Nonempty (↥S)] {M : ℕ} {t : Fin n → Fin v} {keep : Fin v → Prop}
    {q : Fin n → ℤ}

def shaded (c : Spacing d (tip m g) (site G S) (grant (filter u keep))
      (target (G.move L (filter u keep)) S))
    (p : Signal d (tip m g) (site G S) (grant u) (Lines.score s) t)
    (h : Barrier d (tip m g) (site G S) (grant u)) :=
  c.lamp (show Signal d (tip m g) (site G S) (grant (filter u keep))
    (cap t keep (Lines.score s)) t by rw [partial_grant];exact p.trim h keep)

theorem dim (c : Spacing d (tip m g) (site G S) (grant (filter u keep))
      (target (G.move L (filter u keep)) S))
    (p : Signal d (tip m g) (site G S) (grant u) (Lines.score s) t)
    (h : Barrier d (tip m g) (site G S) (grant u))
    (a : Lines.Traced d R q a s) (e : ∀ k, u k ≤ M) :
    Dim (shaded c p h) R q M := by
  have b : Signal d (tip m g) (site G S) (grant (filter u keep))
      (cap t keep (Lines.score s)) t := by rw [partial_grant];exact p.trim h keep
  change Dim (c.lamp b) R q M
  constructor
  · intro i
    have v := b.ceiling i
    have := e (t i)
    unfold grant filter at v
    change cap t keep (Lines.score s) i ≤ _
    split at v <;> omega
  · intro i j y
    have v := a.same i j y
    exact le_antisymm
      ((Spacing.contract _ _).trans v.bound) ((c.lamp b).d.nn ..)
  · intro i j y
    have v := p.restrict h keep (a.same i j y)
    change cap t keep (Lines.score s) i = cap t keep (Lines.score s) j
    have := v.left;have := v.right;omega
  · intro i j y w
    have v := p.restrict h keep (a.same i j y)
    change 0 < cap t keep (Lines.score s) i at w
    change t i = t j
    by_contra n
    have := v.left;have := v.right
    have := b.outer c.barrier w (j:=j) (by omega) n
    have := v.bound;omega
  exact fun i j e => c.allowance b _ (p.restrict h keep (a.edge _ _ e))

theorem at_tip (c : Spacing d (tip m g) (site G S) (grant (filter u keep))
      (target (G.move L (filter u keep)) S))
    (p : Signal d (tip m g) (site G S) (grant u) (Lines.score s) t)
    (h : Barrier d (tip m g) (site G S) (grant u)) (x : ↥S) :
    (shaded c p h).level (tip m g x) = 2*filter u keep (G.site x.val) := by
  have b : Signal d (tip m g) (site G S) (grant (filter u keep))
      (cap t keep (Lines.score s)) t := by rw [partial_grant];exact p.trim h keep
  exact b.exact_score c.barrier x

end Glow
end NR15.Root.High
