import FastLDMI.Blocking.Pipe.Scalar.RefreshBudget

/-! A closed numerical prefix check at the prescribed grid sizes. It includes all costs of mounting the survey, issuing credit to the reset mask, and recovering the live set. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

open Activation Pointer
namespace Mosaic
variable {N ℓ steps group width height : ℕ}
  {i' j' : Fin N} {row col : Fin n} {lane : Fin ℓ}
  {P R S T H Z : Finset (Fin N)}
  {M : Table N K} {p q χ : CursorMap n}

variable {l : Layout n ℓ N} {D : Finset (Fin ℓ)}

variable {u : Buffer V W K} {a : Aperture d.capacity V W}
  {z : LocalData (Fin d.capacity) K}
  {B : Screen.Pages d.side d.levels} {H₀ P₀ S₀ R₀ : Finset (Fin d.capacity)}

def checkLive (x : Curve.Schedule) (h : Curve.Balanced d) (u : Buffer V W K)
    (a : Aperture d.capacity V W) (z : LocalData (Fin d.capacity) K)
    (P S H : Finset (Fin d.capacity)) (b : Screen.Pages d.side d.levels) :=
  let w := deploy x h u a z
  let t := w.value.refresh P S H b
  Result.mk t.value (callWith 5+w.cost+callWith 5+t.cost+produce 1)

theorem checkLive_eq (h : Curve.Balanced d) :
    checkLive x h u a z P₀ S₀ H₀ B =
      let t := (screen x h u a z).refresh P₀ S₀ H₀ B
      ⟨t.value,71+d.capacity*4+t.cost⟩ := by
  simp only [checkLive,deploy_eq,Result.mk.injEq,true_and]
  scalar_charges

theorem checkLive_spec (h : Rates x C d) (y : 0 < x.base)
    (p : u.pending.length ≤ d.globalRank) (q : ∀ i, (z.terms i).length ≤ d.localRank)
    (b : (screen x h.shape u a z).ReadyFor P₀ S₀ R₀ H₀ B)
    (g : (screen x h.shape u a z).Good P₀ S₀ R₀) :
    let o := checkLive x h.shape u a z P₀ S₀ H₀ B
    let t := checkCost x C
    o.value.live = R₀ ∧
    (screen x h.shape u a z).Exact P₀ S₀ R₀ o.value.page ∧
    o.cost*meterScale d + Screen.total t d.successes o.value.page ≤
      refreshBudget d t 2 H₀.card + Screen.total t d.successes B := by
  have c := screen_price (a:=a) h y p q
  have v := Screen.refresh_ok b c g
  simp only [checkLive_eq]
  refine ⟨v.1,v.2,?_⟩
  have w := Screen.refresh_raw b c g h.shape.top
  have z' : 71+d.capacity*4 ≤ every d (checkCost x C) := by unfold every;omega
  have f := Nat.mul_le_mul_right (meterScale d) z'
  change _ * meterScale d + Screen.total _ d.successes _ ≤
    every d _ * meterScale d + Screen.total _ d.successes B + marking d _ * H₀.card at w
  rw [add_mul, refreshBudget, mul_two,add_mul (every d _)]
  omega

end Mosaic

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
