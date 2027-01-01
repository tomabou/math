import FastLDMI.TS2.Stitch.Harvest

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

def deploy (p : Plant.Code) (q : Rates.Factory) (N : ℕ)
    (α : Labels m → K) (b : Recursive.Answer m K) := do
  let tree ← Pulse.fst b
  let r ← Pulse.snd b
  let G ← Pulse.fst r
  let z ← Launch.run (axis m) q.β tree G α
  harvest p q N z

theorem deploy_ok (v : p.Valid) (z : Gliding.Flight.Fleet q.β δ γ)
    (g : Rates.Budget (q.ordinary K N m) false N (8*m+4) E T)
    (r : 0 < m) (t : m ≤ N) (e : Recursive.Valid A w x) (h : Recursive.Legal A)
    (α : Labels m → K) :
    (deploy p q N α (x.tree,x.gauge,x.scalar)).Ensures (Oracle.Offers A α w)
      (Launch.price γ δ (12*N) (8*m+4) + Rates.full N (8*m+4) (8*m+4) E T +
        Transfer.toll q.β K (Rates.depth N) m + 100*(m+1)+18) := by
  obtain ⟨P,f⟩ := e.ordinary.forest
  have u := Launch.run_ok (α:=α) (Gauge.shield _ _) e.alt f (Border.located e) z
    (show (axis m).len ≤ 12*N by rw [axis_eq];omega)
  rw [axis_eq] at u
  unfold deploy
  apply Pulse.after_le (n:=2) le_rfl
    (m:=3+(3+(Launch.price γ δ (12*N) (8*m+4)+1+
      (Rates.full N (8*m+4) (8*m+4) E T+Transfer.toll q.β K (Rates.depth N) m+
        100*(m+1)+8))))
  · omega
  apply Pulse.after_time (n:=2) le_rfl
  apply Pulse.after_time (n:=2) le_rfl
  apply Pulse.Ensures.then_do u
  intro y k
  obtain ⟨L,j,n⟩ := Border.attained e h k
  exact harvest_ok v z.sound g r t n

end
end FastLDMI.TS2.Stitch
