import FastLDMI.Global.Lineup.Amount

/-! # The quadratic price and the variable marginal reservation -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Lineup
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual Seek Vault Windowed Strip Payout Passage
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {T T' : Store V K} {B L M : Matrix V V K} {q r : V → ℤ} {x y : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A B₁ A₁ A₂ : Node V K} {a' : V → Twig V K}
    {s : List V} {b : Entry V W K}

    {Y' : Matrix V V K} {w : Book V K} {c : Entry V W K}

    {keep : Mask V} {l' : ℤ} {F F' J J' : Matrix V V K}

open Delivery
variable {R₀ R₁ : Register V W K} {F₀ F₁ : Matrix W V K} {r₀ : W}
    {cell : Spoke.Cell V K} {gift : Gift V W K} {Z : Info V K} {buckets : Finset ℕ}
    {G : Depot.Grid V W} {pool : List W}

variable {c₀ : Settings V W}

variable {S₁ S₂ : Script V W K} {R₂ : Register V W K} {F₂ : Matrix W V K}

variable {phase : Bool} {solver : Solver K}

variable {left right mid : Option (Node V K)} {blocks : List (Script V W K)} {δ : ℕ}

variable {stream : Feed.Stream (Plan V W K) W K}
variable {q₀ : Device V W} {U₀ Z₀ : Matrix W W K}
variable {R₃ : Register V W K} {F₃ : Matrix W V K}

def strata (n : ℕ) := n.log2 + 2

def overhead (q : Device V W) (β R H : ℕ) :=
  let n := Fintype.card V
  15+2*n*37 + 1000*(q.ω.len+1)*(2*n) +
  unitRate q β R * (q.base^2 * ((12*q.c.γ+11) * (strata n*n))) +
  (Spoke.fee q.c.γ H * ((H+1)*n) + linear q.ω q.c.γ * (strata n*n + 2*n))

def cost (q : Device V W) (β R H : ℕ) (keep : Mask V)
    (R₀ : Register V W K) (S : Script V W K) :=
  overhead q β R H + unitRate q β R * tally (spent keep (debit q.c q.base R₀)) S

theorem priced (a : Whole q₀.c.v q₀.c.γ q₀.c.d univ T S)
    (w : Forest P (inside univ) T L)
    (t : Meter.Cap N univ T H) (β R : ℕ) (keep : Mask V) (R₀ : Register V W K) :
    11 + S.length*37+1+(3+pay q₀ β R keep R₀ S) ≤ cost q₀ β R (H+N) keep R₀ S := by
  have y := a.length w
  rw [Finset.card_univ] at y
  have r := count_area a w
  rw [Depot.level,Finset.card_univ] at r
  have u := wing_blocks (grouped (entire a)) (fun _ p => (a.locate p).2.live w)
  have n := area_bound a w t
  rw [Finset.card_univ] at n
  have c := total_fee (plans a) (fun _ p => depth_bound w t (a.locate p).2) q₀.ω
  let m := Fintype.card V
  have x : tally (stamp q₀.ω q₀.c.γ) S ≤
      Spoke.fee q₀.c.γ (H+N)*((H+N+1)*m) +
        linear q₀.ω q₀.c.γ * (strata m*m + 2*m) :=
    c.trans (Nat.add_le_add (Nat.mul_le_mul_left _ n)
      (Nat.mul_le_mul_left _ (Nat.add_le_add (u.trans r) y)))
  have z : unitRate q₀ β R * (q₀.base^2*((12*q₀.c.γ+11)*tally (weight univ) S)) ≤
      unitRate q₀ β R * (q₀.base^2*((12*q₀.c.γ+11)*(strata m*m))) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ r))
  have b := Nat.mul_le_mul_left (1000*(q₀.ω.len+1)) y
  simp only [cost,pay,overhead,mul_add (unitRate q₀ β R)] 
  dsimp only [m] at x z
  omega

theorem run_ok (a : Whole q₀.c.v q₀.c.γ q₀.c.d univ T S)
    (w : Forest P (inside univ) T L) (m : Mounted q₀.c R₀ F₀ univ T)
    (t : Meter.Cap N univ T H) (h : H+N ≤ R*q₀.base) (g : Cascade keep univ T)
    (u : Adequate q₀ K β R)
    (z : Sweep phase q₀.c q₀.ω solver P keep S R₀ F₀ R₁ F₁) :
    (run phase q₀ solver P.mate keep S (lower phase P R₀ F₀ R₁ F₁)).Ensures
      (· = upper phase P R₀ F₀ R₁ F₁) (cost q₀ β R (H+N) keep R₀ S) := by
  have s : Sync phase R₀ R₀ S := by cases phase;exact rfl; exact fun _ _ => rfl
  apply Ensures.mono _ (priced a w t β R keep R₀)
  exact Pulse.after_time (Strip.make_ok a).2
    (traverse (Strip.make_ok a).1 z u (context a w m t h g) s (Windowed.unique a w))

end
end FastLDMI.Global.Lineup
