import NR53.ClockInvariant
import NR53.ReadRows

/-! Terminal block readout. A zero trial is handled without a
fictitious infinite integer or any assumption of reachability. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Stages Wedge
variable {F U H : Type} [Field F] [DecidableEq F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} 
  {x x' : Packet F} {a : Desk F} {P : H → FamilyOut F (Fin n)} {i j : Fin n}
  {y : Drive F} {z : MapData F} {A : (startHubs R y).Resolution}
  {g : Guide A} {t : ℕ}

variable {v : Fin n → F} {r u : ℤ}
variable {L M k : ℕ}

theorem Journey.zero (j : Journey R x x') (b : k < x.2.1)
    (e : trialRow n x k = 0) : trialRow n x' k = 0 := by
  induction j with
  | stop => exact e
  | @step U H _ D R x v w _ ih =>
    have p : trialRow n (hop x) k = w.guide.pullRow (trialRow n x k) :=
      w.root.updated w.view x.2.2 _ _ b
    apply ih b
    rw [p,e]
    ext i; exact zero_dotProduct _

omit [DecidableEq F] [Fintype U] in
theorem zero_fees (e : v = 0) (a : ℤ) : ¬ fees R P v a := by
  rintro ⟨b,x,y,q,m⟩
  exact m (by simp [e,tested])

def endBlock (n L : ℕ) (x : Packet F) : Trials.Block F :=
  ((x.2.1,n),x.2.2,x.1.1.2,x.1.2.1,L)

def readAll (x : Packet F) (L : ℕ) :=
  Trials.report (endBlock x.1.1.1.1.1 L (finish x))

theorem read_correct [Fintype H] (q : OnRoot R x.1) (d : Guarded x.1 n)
    (m : Sound R x.1 P) (b : k < x.2.1)
    (low : ∀ i, trialRow n x k i ≠ 0 → -(M:ℤ) ≤ evalAt n x.1.1.2 i - x.1.2.1)
    (duration : M+L+2 ≤ x.1.2.2.1) (top : ∀ w, fees R P (trialRow n x k) w → w ≤ L) :
    Trials.Good (fees R P (trialRow n x k)) (readAll x L k) := by
  have j := complete (x := x) q d
  have h : k < (endBlock n L (finish x)).1.1 := by
    change k < (finish x).2.1
    rwa [j.done.2]
  rw [readAll,q.data.length]
  by_cases e : trialRow n x k = 0
  · exact Trials.blank h (j.zero b e) (zero_fees e)
  obtain ⟨r,a⟩ := bid_exists (evalAt n x.1.1.2) x.1.2.1 e
  obtain ⟨u,v,l⟩ := j.transport b m a
  obtain ⟨i,y,f⟩ := a.2
  exact Trials.terminal h v l ((low i y).trans f.ge) duration top

end NR53.Front
