import NR53.FleetHeight
import NR53.HeightReindex
import NR53.LevelRounds
import NR53.WalkRank

/-! Maximum pile height grows by an additive quadratic term in each active round, independently of both the weights and the horizon. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rounds
open Finset Phase Forest Launch Substitute.Pool Packing
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {k : ℕ} {δ : ℝ} {d : Reader F}
open Restart
variable {j q N : ℕ} {s : State F}

def increment (n : ℕ) := (n+1)*n+n

theorem step_short {m p r : ℕ} {A : Mat F m p} {w : Fin p → ℤ} {J : Selection p}
    {S : Selection m} {L : Prices m r} {z : Depot F}
    (u : Branched.Ready A w J S L z) (b : Short z q) (t : ℕ) (l : z.1.1.1.1.1 ≤ N) :
    Short (moved z t) (q+increment N) := by
  obtain ⟨n,U,H,v₀,e₀,D,R,P,f,m,g,y⟩ := u
  have a := Front.walk (y.stacked t)
  have e := a.finished.2.2
  have r : (moved z t).1.1.1.1.1 = n := (congrArg Prod.fst e).trans y.length
  intro i h
  rw [r] at h
  have p := a.height ⟨i,h⟩
  have j : n ≤ N := y.length.symm.trans_le l
  exact p.trans (Nat.add_le_add (b i (by rw [y.length];exact h)) (by unfold increment; gcongr))

/-! Absolute maximum heights for all round entries and the dictionaries immediately after the numerical move. -/
section

theorem inc_le (l : j ≤ N) : increment j ≤ increment N := by unfold increment; gcongr

variable (h : Starts x c) (v : Service k δ d) (e : 0 < δ)
include h v e

end

end NR53.Branched.Rounds
