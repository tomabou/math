import NR15.Root.Scanned

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


variable {ρ : I → ℕ}
  {f g c d a b x y z w p q : I → F} {r s t : F} {i j : I}

namespace M1
open DNS DNS.Spine NR15.Run
variable {v : Seed F} {e : I → ℕ} {χ : I → Bool} {a : Address}
  {n m : ℕ} {l : Stack}

open NR53.Front NR53.Skew.Hubs
variable {D : Mem F} {E : Fin a.1.1 ≃ I} {u : Fin a.1.1 → Fin a.1.1}

theorem pay_rows {J : Type} {x : J → Layout F} {T : J → ℝ}
    (b : Budget T)
    (n : ∀ i, ((x i).2.2.1.1:ℝ) ≤ T i)
    (m : ∀ i, ((x i).2.1:ℝ) ≤ T i)
    (a : ∀ i, ((x i).2.1:ℝ)*(x i).2.2.1.1 ≤ T i) :
    Paid F x (fun i => rows (x i)) T := by
  let v := Fixed.var (F:=F) (X:=Layout F)
  let w := v.snd.snd.fst.fst
  have r := v.snd.fst.payRect w
    (show Fixed F (fun z : (Layout F × ℕ) × ℕ =>
      matrix z.1.1.1.1 (z.1.1.2.2.1.2 z.2) (z.1.1.2.2.1.2 z.1.2)) by circuit)
    x b (fun i => ⟨m i,n i,a i⟩)
  have h := w.payTab (show Fixed F (fun _ : Layout F => (0:ℕ)) by circuit)
    (show Fixed F (fun z : Layout F × ℕ =>
      z.1.2.2.2 (up z.1.1.1 (z.1.2.2.1.2 z.2))) by circuit) x b n
  have d := w.payTab (show Fixed F (fun _ : Layout F => (0:F)) by circuit)
    (show Fixed F (fun z : Layout F × ℕ => z.1.1.2 (z.1.2.2.1.2 z.2)) by circuit) x b n
  exact (v.snd.snd.paid x b).pair (((w.pair v.snd.fst).paid x b).pair (h.pair (r.pair d)))

theorem pay_process : Bill F (Process (F:=F)) := by
  apply Bill.uniform
  intro J x y T z
  have b : Budget T := fun i => (z i).1
  have q := (Fixed.var (F:=F) (X:=Job F) |>.fst.paid x b).seq
    (pay_packet b fun i => (z i).2.1)
  have a := q.fst.seq (Stack.bill.paid (b:=fun i => deck (x i).1)
    fun i => ⟨rfl,b i,(z i).2.2.1⟩)
  let g := fun t : (Stack × ℕ) × Mem ℕ => store t.2 (t.1.1.2 t.1.2) t.1.2
  have n := fun i => (z i).2.2.2.1
  have u := a.seq (DNS.payScan (Fixed.var.fst)
    (show Fixed F (fun _ : Stack => fun _ : ℕ => (0:ℕ)) by circuit)
    (show Fixed F g by unfold g; circuit) b n)
  have d : Paid F x (fun i => setup (x i)) T :=
    Paid.input.pair (q.fst.fst.fst.pair (a.pair u))
  exact (d.seq (pay_rows b n (fun i => (z i).2.2.2.2.1)
    (fun i => (z i).2.2.2.2.2.1))).seq (pay_scan.paid fun i => (z i).2.2.2.2.2.2)

end M1
end NR15.Root.Flag
