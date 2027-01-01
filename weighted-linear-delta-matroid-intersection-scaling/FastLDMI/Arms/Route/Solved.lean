import FastLDMI.Arms.DNS.Main
import FastLDMI.Arms.Route.Ordinary

/-! # Closed routine for a single terminal pair on the ordinary face -/

open Matrix Finset LDMI
namespace FastLDMI.Arms.Route
open TF Coordinates Polar Dag Blocking MM Scaling
noncomputable section
variable {T I K : Type} [DecidableEq T] [DecidableEq I]
    [Fintype T] [Fintype I] [Field K] [DecidableEq K]
    {B : Mat (Axes T I) K} {k : ℕ}

def standard (ii : Axis I) (k : ℕ) : Factory I K :=
  fun B => DNS.splitter (ii.sum ii) hub B k

def capOne (tt : Axis T) (ii : Axis I) (k : ℕ) : Query.Ordinary T I K :=
  firstTask tt ii (standard ii k)

theorem standard_deterministic (tt : Axis T) (ii : Axis I) (k : ℕ) :
    Task.Deterministic (capOne (K := K) tt ii k) :=
  single_deterministic (L := standard ii k) (fun _ => DNS.determined _ _ _ _) tt ii

theorem single_correct (tt : Axis T) (ii : Axis I) (c : Neutral B) (e : Alt B)
    (g : Fintype.card (Pair I) ≤ 2^k) (live : Finset T) :
    ∃ t a i n, capOne tt ii k (B,live,1) (t,a) n ∧ Query.Selected B live 1 t a i ∧
      n ≤ (budget (DNS.budget k) k+325000000)*(Fixed.width T I)^2 :=
  single_run (L := standard ii k) tt ii c e (DNS.splits _ _ _ g) g live

end
end FastLDMI.Arms.Route

