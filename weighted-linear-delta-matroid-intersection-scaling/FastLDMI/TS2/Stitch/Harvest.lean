import FastLDMI.TS2.Stitch.Shape

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2.Stitch
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
open Numeric.Dispatch Scaling
open Recursive (Labels Space Answer PairTable)
set_option synthInstance.maxSize 1800
variable {K : Type} [Field K] [DecidableEq K] {N a m h c E T n k l i b r u v f M H L C D : ℕ}
  {δ γ ε : ℝ} {p : Plant.Code} {s : Tied.Source K} {q : Rates.Factory}
  {A : PairTable m K} {w : Fin m → ℕ} {α : Labels m → K}
  {x : Recursive.Result m K} {y : Store (Space m) K}
  {P : Matrix (Space m) (Space m) K} {j : ℤ}

def harvest (p : Plant.Code) (q : Rates.Factory) (N : ℕ) (y : Store (Space m) K) := do
  let b ← p.ordinary (Space m) K N (8*m+4) (q.ordinary K N m) (axis m) (serialize m) y
  let G ← Pulse.fst b
  let W ← Pulse.snd b
  let d ← Rates.Scalar.levels m
  Transfer.endgame q.β (axis m) (serialize m) d y G W

theorem harvest_ok (v : p.Valid) (z : q.β.Good)
    (g : Rates.Budget (q.ordinary K N m) false N (8*m+4) E T)
    (r : 0 < m) (t : m ≤ N) (e : Border.Reached A w α x y P j) :
    (harvest p q N y).Ensures (Oracle.Offers A α w)
      (Rates.full N (8*m+4) (8*m+4) E T +
        Transfer.toll q.β K (Rates.depth N) m + 100*(m+1)+8) := by
  have i := v.ordinary (Space m) K N _ E T _ (r.trans_le t) (by omega : 0 < 8*m+4)
    (by omega) g (axis m) (serialize m) (e.packet 0).alt e.honest e.final.forest
  unfold harvest
  apply Pulse.Ensures.then_le i
    (m:=3+(3+(100*(m+1)+1+Transfer.toll q.β K (Rates.depth N) m)))
  · omega
  rintro _ ⟨X,d,rfl⟩
  apply Pulse.after_time (n:=2) le_rfl
  apply Pulse.after_time (n:=2) le_rfl
  apply Pulse.fixed (Rates.Scalar.levels_spec r).1 (levels_time r)
  exact (Transfer.endgame_ok z (axis m) (serialize m) (room r) e d).mono
    (toll_le q.β K r t)

end
end FastLDMI.TS2.Stitch
