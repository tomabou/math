import NR15.Flag.SluiceRay
/-! Prepare the physical sweep from the stage list. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Sluice
open NR53 NR15.Run NR15.Flag.Numerical Finset
open NR15.Flag.Aux.Pulse NR15.Flag.Dyad
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {i j k l n m o p t : ℕ} {c : Bool} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

variable {x : Job F} {y : Ids} {d : Mem (Event F)}


theorem paid_num {Y : ι → Ids} (b : Budget T) (s : ∀ i, ((Y i).1:ℝ) ≤ T i) :
    Paid F Y (num ∘ Y) T :=
  pay_scatter Fixed.var.fst
    (show Fixed F (fun y : Ids × ℕ => y.1.2 y.2) by circuit)
    (show Fixed F (fun y : Ids × ℕ => y.2+1) by circuit)
    (show Fixed F (fun _ : Ids => fun _ : ℕ => (0:ℕ)) by circuit) b s

variable {X : ι → Job F}
    (b : Budget T)
    (s : ∀ i, ((rows (X i)).1:ℝ) ≤ T i)
    (q : ∀ i, ((cols (X i)).1:ℝ) ≤ T i)
    (u : ∀ i, (depth (X i):ℝ) ≤ T i)
    (w : ∀ i, ((rows (X i)).1:ℝ)*depth (X i) ≤ T i)
    (v : ∀ i, ((rows (X i)).1:ℝ)*(cols (X i)).1 ≤ T i)
include b s q u w v in
theorem paid_chart : Paid F X (chart ∘ X) T := by
  let R := Fixed.var (F:=F) (X:=Job F)
  let Z := Fixed.var (F:=F) (X:=Job F × Mem ℕ)
  let dx := R.snd.fst.fst.fst
  let dz := Z.fst.snd.fst.fst.fst
  let W := Paid.input (F:=F) (a:=X) (T:=T)
  have e := W.pair (W.fst.fst.seq (paid_num b s))
  have a := e.seq (dz.payTab (Fixed.num 0)
    (show Fixed F (fun y : (Job F × Mem ℕ) × ℕ => position y.1 y.2) by circuit) _ b u)
  have c := e.seq (Z.fst.fst.fst.fst.payRect dz
    (show Fixed F (fun y : ((Job F × Mem ℕ) × ℕ) × ℕ => charge y.1.1 y.1.2 y.2) by circuit)
    _ b (fun i => ⟨s i,u i,w i⟩))
  have d := dx.payTab (show Fixed F (fun _ : Job F => ((0:ℤ),(0:ℤ))) by circuit)
    (show Fixed F (fun y : Job F × ℕ => band y.1 y.2) by circuit) X b u
  have h := R.fst.fst.fst.payRect R.fst.snd.fst
    (show Fixed F (fun y : (Job F × ℕ) × ℕ => start y.1.1 y.1.2 y.2) by circuit)
    X b (fun i => ⟨s i,q i,v i⟩)
  have m := (show Fixed F (fun _ : Job F => fun _ : ℕ => (0:ℤ)) by circuit).paid X b
  exact ((W.fst.fst.fst.pair W.fst.snd.fst).pair
    (W.snd.fst.fst.fst.pair W.snd.fst.snd.fst)).pair ((a.pair c).pair ((m.pair d).pair h))

end NR15.Flag.Aux.Sluice

