import NR15.Flag.ScriptReads

/-! The stage records require four linear gathers, each with one
entry per stage. These gathers are included in the replay price. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Script
open NR53 NR15.Run NR15.Root.Flag Numerical Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p a b o w r : ℕ}
    {δ : ℝ} {ι : Type*} {T : ι → ℝ}
    {G H : Mem F}
variable {X : Trial F} {A : Track F} {v : Static.Answers F}

variable {b : ι → Trial F} {R : ι → ℕ}

theorem paid_plan (u : Budget T) (h : ∀ i, ((b i).1.1:ℝ) ≤ T i) :
    Paid F b (plan ∘ b) T := by
  let a := fun i => (b i).1
  let g := Fixed.var (F:=F) (X:=Trial F)
  let y := Fixed.var (F:=F) (X:=Trial F × ℕ)
  let q := y.fst.fst.snd.get y.snd
  have z : Paid F b (names ∘ a) T := g.fst.fst.payTab
    (show Fixed F (fun _ : Trial F => ((0:ℕ),fun _ : ℕ => (0:ℕ))) by circuit)
    q.fst.fst b u h
  have f : Paid F b (flags ∘ a) T := g.fst.fst.payTab
    (show Fixed F (fun _ : Trial F => fun _ : ℕ => false) by circuit)
    q.fst.snd b u h
  have c : Paid F b (actions ∘ a) T := g.fst.fst.payTab
    (show Fixed F (fun _ : Trial F => blank F) by unfold blank; circuit)
    q.snd.snd b u h
  have r : Paid F b (records ∘ a) T := g.fst.fst.payTab
    (show Fixed F (fun _ : Trial F =>
      ((fun _ : ℕ => ((0:ℕ),(0:F))),fun _ _ : ℕ => (0:F))) by circuit)
    (q.snd.fst.pair (show Fixed F (fun _ : Trial F × ℕ => fun _ _ : ℕ => (0:F)) by circuit))
    b u h
  have p := Paid.input (F:=F) (a:=b) (T:=T)
  exact (c.pair ((Fixed.bit false).paid b u)).pair
    ((((p.fst.fst.pair f).pair z).pair (p.snd.fst.pair r)).pair p.snd.snd)

theorem paid (d : 0 < δ) (w : ∀ i, Static.Permit (book (b i)) (R i))
    (u : Budget T) (h : ∀ i, ((b i).1.1:ℝ) ≤ T i)
    (t : ∀ i, Static.budget δ (plan (b i)) (R i) ≤ T i) :
    Paid F b (run ∘ b) T := by
  apply (paid_plan u h).seq
  exact (Static.paid_execute (a:=plan ∘ b) d w).mono t

end NR15.Flag.Script
