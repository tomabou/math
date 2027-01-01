import FastLDMI.Global.Strip.Extent

/-! # Pointwise and total capacity of the marginal reservation -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Strip
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual Seek Vault Windowed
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


def size (b : Entry V W K) := b.scope.card

theorem area_sum (a : Outline v γ d u A S) :
    tally Strip.size S ≤ (depth A + 1) * A.scope.card := by
  induction a with
  | point | pair =>
    simp only [Seek.tally,List.map_singleton,List.sum_singleton,Strip.size,Manual.leaf]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  | @fork u C h q l φ x a p order z m s f e y ih =>
    rw [tally_cons,tally_flat _ e.1,add_mul,one_mul,add_comm]
    apply Nat.add_le_add_right
    conv_rhs => rw [← s.parts,Finset.mul_sum]
    exact sum_le_sum fun _ t => (ih _ t).trans (Nat.mul_le_mul_right _ (depth_child t))

theorem area_bound (a : Whole v γ d E T S)
    (y : Forest P (inside E) T L) (z : Meter.Cap N E T H) :
    tally Strip.size S ≤ (H+N+1)*E.card := by
  obtain ⟨l,w,t,g,rfl⟩ := a.layout
  rw [tally_flat _ t]
  conv_rhs => rw [← Small.partition y.toSurface,Finset.mul_sum]
  apply sum_le_sum
  intro i p
  apply (area_sum (g i p)).trans
  exact Nat.mul_le_mul_right _ (Nat.succ_le_succ (depth_bound y z ⟨i,p,.self _⟩))

theorem tally_le {f g : Entry V W K → ℕ} (a : ℕ)
    (e : ∀ b ∈ S, f b ≤ a * g b) : tally f S ≤ a * tally g S := by
  induction S with
  | nil => exact Nat.zero_le _
  | cons b S ih =>
    rw [tally_cons,tally_cons,mul_add]
    exact Nat.add_le_add (e _ List.mem_cons_self) (ih (fun _ p => e _ (List.mem_cons_of_mem _ p)))

theorem debt_bound (a : Whole v γ d E T S)
    (y : Forest P (inside E) T L) (z : Meter.Cap N E T H)
    (c₀ : Settings V W) (k : ℕ) (R : Register V W K) :
    tally (debit c₀ k R) S ≤ impulse c₀ k * ((H+N+1)*E.card) :=
  le_trans (tally_le _ fun _ p => debit_bound _ _ _ ((a.locate p).2.live y))
    (Nat.mul_le_mul_left _ (area_bound a y z))

end
end FastLDMI.Global.Strip
