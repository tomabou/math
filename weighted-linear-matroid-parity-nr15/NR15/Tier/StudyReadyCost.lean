import NR15.Tier.StudyInputCost
/-! Combine the two projections without reading latent state.
The long walk receives a thin physical packet, one ranked matrix
and the frozen index computed in the stationary reconstruction. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Phys NR53.Skew NR53.Front Finset Classical
open NR53.Branched NR15.Digit NR53.Phase NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {T : I → Stage F} {X : I → Digit.Frame F} {σ : ℝ} {k d : ℕ}

abbrev inputRow (t : Stage F) (x : Digit.Frame F) (a : Mem F) :=
  (ranked t x,signal t (reset t x) a,size t x)
abbrev arguments (t : Stage F) (x : Digit.Frame F) (a : Mem F) :=
  (Uncut.arguments (z t x a) (size t x) (high t) (volume t) 1 (values t x a),token t x)

theorem paid_values (p : 3/2 ≤ σ) (m : 2 ≤ k)
    (h : ∀ i, Thin (T i) (X i)) (f : I → Mem F) :
    Paid F (fun i => inputRow (T i) (X i) (f i))
      (fun i => values (T i) (X i) (f i)) (fun i => (T i).bill σ k) := by
  have b : Budget (fun i => fee σ (T i)) := fun i => room p _
  have y : ∀ i, (↑(size (T i) (X i)+1:ℕ):ℝ) ≤ fee σ (T i) := by
    intro i
    have r : size (T i) (X i) ≤ 2*((T i).pairs+(T i).rows) := (h i).cert.reset_ok.openFrame.span
    have l := (T i).bounds
    exact le_trans (by unfold span;norm_cast;omega) (covers p _)
  exact (pay_update (fun i => inputRow (T i) (X i) (f i)) b y).grow _ (fun i => allowance p _ m)

theorem launch_cost (p : 3/2 < σ) (m : 2 ≤ k) (l : 1 ≤ d)
    (h : ∀ i, Thin (T i) (X i)) (f : I → Mem F) :
    Paced F (fun i => source (T i) (X i) (f i)) (fun i => arguments (T i) (X i) (f i))
      (fun i => (T i).bill σ k) (fun i => (T i).limit d) := by
  let A := fun i => (T i).bill σ k
  let B := fun i => (T i).limit d
  have b : Budget A := fun i => (T i).budget (by linarith : 0 ≤ σ) _
  have c := Paced.input (F:=F) (a:=fun i => source (T i) (X i) (f i)) (T:=A) (Q:=B)
  have q := c.fst.pair c.snd.fst
  have r := q.seq (pay_reset p m l h)
  have s := q.seq (pay_skin p m l h)
  have e := c.fst.pair r.fst
  have j := fun i => (h i).cert.thin
  have w := e.seq ((pay_amount p.le m j).paced B)
  have a := (c.fst.pair (r.fst.pair c.snd.snd)).seq ((pay_signal p.le m j f).paced B)
  have y := (s.pair (a.pair w)).thenFixed fixed_install b
  have v := e.seq ((pay_layout (X:=X) (T:=T) p.le m).paced B)
  have g := (r.snd.fst.pair (a.pair v.snd.fst)).seq ((paid_values p.le m h f).paced B)
  exact (v.pair (y.pair g)).pair r.snd.snd

end NR15.Tier.Study
