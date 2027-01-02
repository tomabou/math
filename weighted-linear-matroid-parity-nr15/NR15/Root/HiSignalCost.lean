import NR15.Root.HiStep
import NR15.Root.HighReserve

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Glide
open NR15.Flag NR53.Forest NR53.Phys NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F]
  {t : Stage F} {x : Digit.Frame F} {s : Search.Labels} {K W : Grid F} {p : Mouth.Scale}
  {j c b : ℕ} {δ : ℝ} {v : Body F}
open NR15.Flag.Aux
variable {I : Type*} {l k : ℕ}


def Signal.setup (u : Signal F c) :=
  (Consent.source u.t u.x u.pair,scale u.t u.x u.v.j)

theorem prune_rate (t : Stage F) (d : 0 ≤ δ) (k : ℕ) :
    Prune.price t ≤ Epoch.rate δ k (size t) := by
  have h : 2*t.rows ≤ rank (size t) := by have := small_r t;omega
  exact (mul_le_mul (Nat.cast_le.mpr (h.trans (sized t).rows)) (Nat.cast_le.mpr h)
    (by positivity) (by positivity)).trans (base_rate t d k)

theorem pay_display {l : ℕ} (V : I → Body F) (d : 0 ≤ δ) :
    Paid F (fun i => (V i).code) (fun i => (V i).t.record (showAt (V i)))
      (fun i => Epoch.rate δ l (size (V i).t)) := by
  have w := Paid.input (F:=F) (a:=fun i => (V i).code)
    (T:=fun i => Epoch.rate δ l (size (V i).t))
  have s := w.snd.fst.snd.fst
  exact s.fst.pair (s.seq ((Prune.paid _ _).mono (fun _ => prune_rate _ d _)))

section
variable (U : I → Signal F c)
local notation "X" => (fun i => Body.code (Signal.v (U i)))
local notation "B" => (fun i => Epoch.rate δ l (size (Signal.t (U i))))

theorem pay_setup (d : 0 ≤ δ) : Paid F X (fun i => (U i).setup) B := by
  have b : Budget B := fun i => (sized _).ample d l
  have a := Paid.input (F:=F) (a:=X) (T:=B)
  have s := pay_display (l:=l) (fun i => (U i).v) d
  have r := s.fst.fst.fst
  have h := r.fst.seq (Ordinary.Route.SquareRoot.paid_sqrt F _ b
    (fun i => le_trans (Nat.cast_le.mpr (show (U i).t.rows ≤ rank (size (U i).t) by
      have := small_r (U i).t;omega)) (rank_rate _ d l)))
  have z := s.snd.fst.snd.snd.fst.fst.fst.fst.fst.snd
  let f := fun q : (ℕ × ℕ) × ℕ × ℕ × ℕ =>
    let p := 1048576*(q.1.2+q.1.1+1)
    ((p,1048576*(q.1.1+1)),q.2.2.2,2*p*(q.2.1+1+q.2.2.1))
  have y : Fixed F f := by unfold f;circuit
  exact (s.pair (a.snd.fst.snd.snd.pair a.snd.snd)).pair
    ((r.pair (h.pair (a.fst.pair z))).thenFixed y b)

theorem pay_quick (d : 0 < δ) (a : ∀ i, rate δ (U i).t 1 ≤ B i)
    (z : ∀ i, window (U i).t (U i).x = 1) :
    Paid F X (fun i => quick (U i).t (U i).x) B := by
  refine (pay_setup U d.le).fst.fst.seq ((paid_vote _ _ (δ:=δ)).fst.mono ?_)
  intro i
  refine (fee_le (U i).board d).trans ?_
  rw [z];exact a i

end
end Glide
end NR15.Root.High
