import NR53.TilePay

/-! Read all entries at the common end time of a sequence of rectangular shears. The read schedule is computed from the sizes by a scalar scan. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Contacts.Remap.Runs
open Finset Nested Postorder Postorder.Split PartialMove Elim
variable {F : Type} [Field F] [DecidableEq F]
  {x : Work F} {d : Table} {a b i j k m n o r t : ℕ}
  {ι : Type*} {δ σ : ℝ} {T : ι → ℝ}

def lastRead (x : Work F) := tab (0,0) x.span (fun i => (i,x.count))

def finalJob (x : Work F) : PartialMove.Job F :=
  ((x.size,x.span),x.view,x.tasks,lastRead x,lastRead x)

def finalGrid (x : Work F) := PartialMove.solve (finalJob x)

theorem final_at (g : Batch.Ready x.input) (a : i < x.size) (b : j < x.span) :
    finalGrid x i j = x.atStep x.count i j := by
  have p := a.trans_le x.long
  have l (k) (h : k < x.span) : lastRead x k = (k,x.count) := tab_in _ _ h
  have u := exact_result (D:=x.view) (lastRead x) (lastRead x) (computed (g.pos.trans_le g.box) g.known)
    i a j b (by rw [l i p];exact p) (by rw [l j b];exact b)
  change finalGrid x i j = x.atStep (PartialMove.time x.size (lastRead x) (lastRead x) i j)
    (lastRead x i).1 (lastRead x j).1 at u
  rwa [PartialMove.time,l i p,l j b,min_self,min_eq_right x.before.le] at u

theorem folded_final (g : Valid x d) (a : i < x.d) (b : j < x.width) :
    finalGrid (fold x d) i j = x.atStep x.count i j := by
  rw [final_at g.ready (a.trans_le (fold x d).rows) (b.trans_le (fold x d).wide)]
  exact (g.agrees le_rfl a b).trans (by rw [g.blocks.last])

theorem pay_job (w : ι → Work F) :
    Paid F w (fun i => finalJob (w i)) (area ∘ w) := by
  have b := budget w
  have u := Fixed.var (F:=F) (X:=Work F × ℕ)
  have v := fixed_span.payTab ((Fixed.num 0).pair (.num 0))
    (u.snd.pair (u.fst.seq fixed_count)) w b (fun _ => (bounds _).2.2.2)
  exact ((fixed_size.pair fixed_span).paid w b).pair ((pay_view w).pair
    ((pay_tasks w).pair (v.pair v)))

theorem pay_final (P : ProductSpec F σ (fun n b => b ≤ n)) (h : 2 < σ) (w : ι → Work F) :
    Paid F w (fun i => finalGrid (w i)) (fun i => bill σ (w i)) := by
  have c := PartialMove.paid (fun i => finalJob (w i))
    ⟨P,h,fun i => (w i).pos_size,fun i => (w i).long⟩
  exact ((pay_job w).mono (fun i => area_bill _ h.le)).seq
    (c.mono (fun i => le_mul_of_one_le_left (WideChoice.nonneg ..)
      (by simp [Batch.layers] : (1:ℝ) ≤ Batch.layers (w i).input)))

end NR53.Contacts.Remap.Runs
