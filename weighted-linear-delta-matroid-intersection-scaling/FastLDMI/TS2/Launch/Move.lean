import FastLDMI.TS2.Launch.Mask
import FastLDMI.TS2.Gauge.Walk

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global
noncomputable section
namespace Launch

open Recursive Activation Gauge Current
variable {m : ℕ} {K : Type} [Field K]
    {L M R : Matrix (Space m) (Space m) K} {B G Q : PairTable m K}
    {S : Chart (Nodes m) (Fin m) K} {α g : Labels m → K} {d : Axis (Space m)}
    {x y z : Store (Space m) K} {l u : ℤ}

open Pulse (ref read test tab fill test_val test_time tab_val tab_le fill_val fill_time
  cell equal fadd fsub fmul intAdd bind_time bind_val ref_val ref_time)

variable [DecidableEq K] {β : MM.Bank} {γ ε : ℝ} {N : ℕ}
    {r : (Space m → K) × ℤ}

def Cert (S : Chart (Nodes m) (Fin m) K) (α : Labels m → K) (z : Store (Space m) K) :=
  ∃ M c, Final (first S α) (main m) z M c ∧
    ∀ J, (plant S).paired id J → cost (plant S).pay J < c

def start (q : Space m → ℤ) := Activation.norm q + Activation.norm q
def gap (l u : ℤ) := l + l + u + 1

theorem beginning (q : Space m → ℤ) :
    Activation.norm q ≤ start q ∧ 0 ≤ start q := by
  have : 0 ≤ Activation.norm q :=
    (abs_nonneg _).trans (norm_le q (main m))
  unfold start
  omega

theorem move_ok (v : Safe (Tier.plain (first S (Q *ᵥ α))) (main m))
    (a : Alt S.mat) (F : Arbor.Forest (plant S) All x L)
    (h : Current.Result S Q α L r) (s : Gliding.Flight.Fleet β ε γ) (t : d.len ≤ N) :
    (moving d β mate (main m) (gap (start x.q) r.2) (fresh x (start x.q) r.1)).Ensures
      (Cert S (Q *ᵥ α)) (movingCost γ ε N d.len) := by
  let y := fresh x (start x.q) r.1
  obtain ⟨w,b⟩ := beginning x.q
  have f : Arbor.Forest (first S (Q *ᵥ α)) All y L := by
    unfold y
    rw [h.1]
    exact fresh_ok F a w _
  have e : y.q (main m) = start x.q :=
    if_pos (e:=x.q (main m)) (t:=start x.q) (show mate (main m) = main m from rfl)
  have k : 0 ≤ r.2 := by
    have := h.2 (axes ∅ ∅) ((Arbor.paired _ _).mpr ⟨∅,rfl⟩)
    simpa [cost,axes] using this
  have u : 0 ≤ gap (start x.q) r.2 := by unfold gap;omega
  have alt := (before a (Q *ᵥ α)).checked
  have even : y.q (main m) % 2 = 0 := by rw [e];unfold start;omega
  obtain ⟨j,l⟩ := Activation.run s t f alt (h:=main m) (by rfl) even u
  obtain ⟨M,g⟩ := Gauge.finish v alt (fun i => low w (plant S) i) j
  refine ⟨⟨_,_,g,?_⟩,l⟩
  intro J p
  have := h.2 J p
  change _ < -start x.q + gap (start x.q) r.2 - y.q (main m)
  unfold gap
  omega

end Launch

end
end FastLDMI.TS2
