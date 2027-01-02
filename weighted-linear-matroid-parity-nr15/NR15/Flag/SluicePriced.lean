import NR15.Flag.SluiceResult
/-! Both physical overlays are computed for one sweep charge. -/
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

variable {X : ι → Job F}
    (b : Budget T)
    (s : ∀ i, ((rows (X i)).1:ℝ) ≤ T i)
    (q : ∀ i, ((cols (X i)).1:ℝ) ≤ T i)
    (u : ∀ i, (depth (X i):ℝ) ≤ T i)
    (w : ∀ i, ((rows (X i)).1:ℝ)*depth (X i) ≤ T i)
    (v : ∀ i, ((rows (X i)).1:ℝ)*(cols (X i)).1 ≤ T i)
    (g : ∀ i, (depth (X i):ℝ)*(cols (X i)).1 ≤ T i)

include b u q g in
theorem paid_pivots :
    Paid F (setup ∘ X) (pivots ∘ setup ∘ X) T := by
  let z := Fixed.var (F:=F) (X:=Page F)
  let r := z.fst.fst
  let m := r.snd.fst.fst.fst
  let W := (Paid.input (F:=F) (a:=setup ∘ X) (T:=T)).fst.fst
  have e := m.payTab (Fixed.num 0)
    (show Fixed F (fun x : Page F × ℕ => label x.1.1.1 x.2) by circuit) (setup ∘ X) b u
  have k := m.payRect r.fst.snd.fst
    (show Fixed F (fun x : (Page F × ℕ) × ℕ => pin x.1.1 x.1.2 x.2) by circuit)
    (setup ∘ X) b (fun i => ⟨u i,q i,g i⟩)
  exact ((W.snd.fst.fst.fst.pair e).pair W.fst.snd).pair (k.pair W.snd.snd)

include b s q u w v g
theorem paid_run (z : Paid F (chart ∘ X) (result ∘ X) T) :
    Paid F X (runAll ∘ X) T := by
  have e := (Paid.input (F:=F) (a:=X) (T:=T))
  have v₀ : Paid F X (setup ∘ X) T :=
    (e.pair (e.fst.fst.seq (paid_num b s))).pair ((paid_chart b s q u w v).seq z)
  have l := ((show Fixed F (data (F:=F)) by circuit).paid (setup ∘ X) b)
  exact v₀.seq ((l.seq (paid_copy b s q v)).pair
    ((paid_pivots (X:=X) b q u g).seq (paid_copy b u q g)))

variable {N A B D V O : ι → ℕ} {M : ι → Mem (Event F)}
theorem priced (pos : 0 < δ)
    (r : ∀ i, Law (X i) (N i))
    (y : ∀ i j, j < depth (X i) → (((path (X i)).2 j).1) = M i (O i+j))
    (l : ∀ i, ((rows (X i)).1+depth (X i)+2)*(cols (X i)).1 ≤ D i*A i)
    (h : ∀ i, N i*cap (X i) ≤ D i*B i)
    (t : ∀ i, Debt.value (rule (M i)) (A i) (B i) (O i) (depth (X i)) ≤ V i)
    (p : ∀ i, Debt.rayPrice δ (chart (X i)) (D i) (V i) ≤ T i) :
    Paid F X (runAll ∘ X) T := by
  have z := Pulse.projected (X:=chart ∘ X) pos (fun i => (r i).ray)
    (fun i => project (x:=X i) (y i)) l h t
  exact paid_run b s q u w v g (z.mono p)

end NR15.Flag.Aux.Sluice

