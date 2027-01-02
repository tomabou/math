import NR15.Tier.MidPaid
/-! From the high-band exit to the already verified closing algorithm. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Mid
open NR53 NR53.Snapshot NR15.Digit NR15.Flag NR15.Flag.Tail
open NR15.Tier.Study (span radius radius_bound)
open Finset
variable {F : Type} [Field F] [DecidableEq F] {σ δ : ℝ}
  {t : Stage F} {h b q f n d k l g u a j m : ℕ}
  {V W : t.Snapshot} {X Y : Selection t.pairs} {B C : Counts}

variable {S Z : Type} {r : Engine F S Z}
namespace Engine

variable {x : Stage F → Digit.Frame F}
  (e : PaidSteps r δ d n q) (p : 0 < δ)
  (z : ∀ t, Launch t (x t) n)
include e z

theorem ended (t : Stage F) : ¬ large r t (r.clock t (x t) (count n t)) := by
  obtain ⟨_,C,u,a,l,k,g,w,m,_⟩ := trace e.toRuns (z t) (count n t)
  obtain ⟨_,y⟩ := (z t).past
  have b := paid_bound (radius t) (radius_pos _) (radius_bound t).1 (e.factor t) y
    (initial_bound _ (z t).trimmed) (z t).tiny w
  exact fun h => b.1.not_ge (m h)

include p
theorem paced :
    Paced F (fun t => src t (x t))
      (fun t => Digit.bare (r.terminal n t (x t))) (r.price δ d n) (fun t => t.limit q) := by
  have u := e.closePaid.pull (fun t =>
    ⟨⟨t,r.clock t (x t) (count n t),visited e.toRuns (z t) _⟩,ended e z _⟩)
  exact (((Paced.input.fst.fst.pair (compute e p z)).pair Paced.input.snd)).seq u

end Engine
open Engine
variable (x : Summit.Exit F σ) (e : PaidSteps r δ d x.small q)
  (p : 0 < δ) (s : 3/2+δ ≤ σ)
  (y : ∀ t, r.factor t+1 ≤ k*(logs t)^j)
include x p s

theorem input :
    Paced F Stage.input (fun t => src t (x.last t))
      (fun t => t.bill σ (x.degree+d+j+2)) (fun t => t.limit (x.delay+q)) := by
  have z := (x.paid.mono (U:=fun t => t.bill σ (x.degree+d+j+2))
    (fun t => rate_mono t.pos le_rfl (by omega))).cap
    (P:=fun t => t.limit (x.delay+q)) (fun t =>
      Nat.pow_le_pow_right (logFactor_pos _) (Nat.le_add_right ..))
  exact (((Stage.pay_task (by linarith) _).paced _).pair z).pair
    ((Late.paid_radius (by linarith) (by omega)).paced _)

include e y
def assemble : Late.Entry F σ 0 where
  degree := x.degree+d+j+2
  delay := x.delay+q
  last t := r.terminal x.small t (x.last t)
  cutoff t := Mid.cutoff (radius t)
  excess _ := 4
  scale := 6
  starts t := final e.toRuns (enter x t)
  excess_bound _ := round _
  size _ := by norm_num
  paid := (input (q:=q) (d:=d) (j:=j) x p s).seq
    (((paced e p (enter x)).grow (factor x.small k * Digit.scale (3/2+δ) 72000 (d+j+1))
      (U:=fun t => t.bill σ (x.degree+d+j+2)) (fun t => debit_total p (y t) _ _ s (by omega))).cap
      (fun t => Nat.pow_le_pow_right (logFactor_pos _) (Nat.le_add_left ..)))

end NR15.Mid
