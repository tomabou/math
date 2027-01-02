import NR15.Root.Preflight

/-! Compiled one-layer verdict plus persistent reverse update. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Layers
open NR53 NR15.Run Finset RangeCheck
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ} {χ : I → Bool}
  {a n b : ℕ} {i j : I} {S T C A B : Finset I}
  {δ E : I → Finset I} {r : Mem ℕ}
  {m : Mem Bool} {z : Spool} {f : Forest.Data}
  {q : Mem Cell}
  {x : Stencil F} {μ : Mem ℕ} {u : Stack}
  {l : Layer} {y : Desk}

abbrev Report := Desk × World
def begin (z : Launch F) (a : Desk × Desk) := start z.1.1 z.1.2.1 a.1 z.2.1
def Sweep : Row (Item F) Report := fun z w t =>
  1 ≤ t ∧ ∃ v a, Drafting z v t ∧ Pair (z,v) a t ∧
    ∃ s b, Engine.run Sparse.probe (begin (z,v) a) s b ∧ b ≤ t ∧ w = (a.2,s.2)

theorem pay_sweep : Bill F (Sweep (F:=F)) := by
  apply Bill.uniform
  intro J a b T h
  choose v c p q s d u g y using fun i => (h i).2
  have t : Budget T := fun i => (h i).1
  have w := Paid.input.pair (pay_draft.paid (a:=a) p)
  have r := w.seq (pay_pair.paid q)
  let f := fun z : Launch F × Desk × Desk => begin z.1 z.2
  have m := ((w.pair r).thenFixed (show Fixed F f by unfold f; circuit) t).seq
    ((Sparse.pay_run.paid u).mono g)
  exact (r.snd.pair m.snd).congr (fun i => (y i).symm)

theorem Valid.sweep (p : Valid K L δ e χ x μ A) (h : At x e (edges K δ) A l)
    (b : Base e (edges K δ) (core (edges K δ) A) y r)
    (j : units x μ e A ≤ limit (cap x)) :
    ∃ z : Report, ∃ f s, Sweep (x,l,y) z (rate (cap x) (units x μ e (rim (edges K δ) A))) ∧
      Base e (edges K δ) A z.1 f ∧
      Desk.Valid (sparseTrial K L A) δ e z.2.1 s ∧
      World.Verdict (sparseTrial K L A) e z.2 s := by
  obtain ⟨w,f,t,m,q,u,v⟩ := p.run h b j
  have a : ((front l).1:ℝ) ≤ rate (cap x) (units x μ e (rim (edges K δ) A)) :=
    (Nat.cast_le.mpr ((Nat.le_add_right _ _).trans (p.tape h).2)).trans
      ((le_add_of_nonneg_left zero_le_one).trans (rate_ge ..))
  refine ⟨((rise y l r).1,w),(rise y l r).2,f,?_,p.extend h b,u,v⟩
  exact ⟨rate_pos ..,_,(graft x l y r,(rise y l r).1),p.draft h b,
    ⟨rate_pos ..,a,rfl⟩,_,_,m,q,rfl⟩

end NR15.Root.DNS.Layers
