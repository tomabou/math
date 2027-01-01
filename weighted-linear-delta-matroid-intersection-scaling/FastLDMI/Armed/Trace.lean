import FastLDMI.Armed.Split
import FastLDMI.Leap.Trace

open Matrix Finset Sum
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Armed
open Arbor Polar Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {D J : Finset V} {R S : Rep V K} {T : Table V K} {r s : U} {A : Matrix V V K}
open Small Isle
variable {G H : Charge V K} {τ : Twig V K} {t n B : ℕ} {d : Motion.Decision V K}
open Stability

theorem trace [DecidableEq K] (r : Rule C J t G) (k : J ⊆ C)
    {o : Leap.Report V K} (v : Leap.Trace P C h x L p f l o M) :
    total G C o.store ≤ total G C x + (t : ℤ) * gap P.mate J x o.store l := by
  induction v with
  | nil => simp [Leap.stop]
  | endRun z g b s =>
    exact le_trans (jump r k z b _) (le_add_of_nonneg_right (mul_nonneg
      (Int.ofNat_nonneg _) (gap_pos (b.lift z s).shift _ k)))
  | @tick x L p f u a b M z g w _ tr ih =>
    have q : total G C a.store ≤ total G C x + (t : ℤ) * gap P.mate J x a.store 1 := by
      rw [w.eqn]; exact charge r k z w.found
    rw [gap_append P.mate J x a.store _ 1 u,mul_add,← add_assoc]
    exact ih.trans (add_le_add_left q _)


end
end FastLDMI.Armed
