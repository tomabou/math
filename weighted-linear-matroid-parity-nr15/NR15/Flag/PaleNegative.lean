import NR15.Flag.BrineJob
import NR15.Flag.MixStorage
/-! Compiling all old-arm coefficients and all dark-to-white
fringe contacts. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Brine
open NR53 NR15.Run NR15.Flag.Numerical Finset Module
open NR15.Flag.Ordered NR15.Flag.Ordered.Pale NR15.Flag.Ordered.Bundle
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}


def negative (x : Ticket F) : Grid F :=
  let y := align x
  Tile.paste y.1.1 y.2.1 (fun i j => -contact y i j) (fun _ _ => 0)

theorem negates (x : Ticket F) (i j : ℕ) :
    negative x i j = -table x i j := by
  simp only [negative,table,takeRows,Tile.value]
  split <;> simp

abbrev Wrap (F : Type) := (Ids × Mem ℕ × Mem ℕ) × Grid F
def packed (x : Wrap F) :=
  scatter x.1.1.1 (fun i => x.1.2.1 (x.1.2.2 (x.1.1.2 i)))
    (fun i => x.2 (x.1.1.2 i)) (fun _ _ => 0)
def recover (x : (Ticket F × Mem ℕ × Mem ℕ)) :=
  packed ((x.1.1.1,x.2),negative x.1)

variable {a : Ticket F} {M P : Mem ℕ}
theorem recover_at (l : i ∈ Tile.names a.1.1)
    (f : Set.InjOn (M ∘ P) (Tile.names a.1.1)) (j : ℕ) :
    recover (a,M,P) (M (P i)) j = -table a i j := by
  obtain ⟨r,h,rfl⟩ := mem_image.mp l
  have b : recover (a,M,P) (M (P (a.1.1.2 r))) = negative a (a.1.1.2 r) :=
    scatter_on (dest:=fun k => M (P (a.1.1.2 k)))
      (f:=fun k => negative a (a.1.1.2 k))
      (mem_range.mp h) (fun k w e => congrArg (negative a)
        (f (mem_image_of_mem _ (mem_range.mpr w)) (mem_image_of_mem _ h) e.symm))
  rw [b,negates]

theorem paid_negative {x : ι → Ticket F} (h₀ : Budget T)
    (e : ∀ i, (Bundle.count (x i).2.1.1.1:ℝ) ≤ T i)
    (r : ∀ i, (Tile.cells (x i).1.1 (selected (x i).2.1.1.1):ℝ) ≤ T i) :
    Paid F x (negative ∘ x) T := by
  have u := (Fixed.var (F:=F) (X:=Ticket F)).paid x h₀
  have v := u.snd.fst
  have p : Paid F x (align ∘ x) T :=
    u.fst.pair ((v.fst.fst.seq (paid_selected h₀ e)).pair
      ((v.seq (paid_keyed h₀ e)).pair u.snd.snd))
  exact p.seq (Tile.paid Fixed.var.fst.fst Fixed.var.snd.fst
    (show Fixed F (fun y : (Work F × ℕ) × ℕ => -contact y.1.1 y.1.2 y.2) by circuit)
    (show Fixed F (fun _ : Work F => (fun _ _ : ℕ => (0:F))) by circuit)
    h₀ r)

theorem paid_recover {x : ι → Ticket F × Mem ℕ × Mem ℕ} (h₀ : Budget T)
    (e : ∀ i, (Bundle.count (x i).1.2.1.1.1:ℝ) ≤ T i)
    (r : ∀ i, (Tile.cells (x i).1.1.1 (selected (x i).1.2.1.1.1):ℝ) ≤ T i)
    (s : ∀ i, ((x i).1.1.1.1:ℝ) ≤ T i) :
    Paid F x (recover ∘ x) T := by
  have u := (Fixed.var (F:=F)).paid x h₀
  have p := (u.fst.fst.fst.pair u.snd).pair (u.fst.seq (paid_negative h₀ e r))
  exact p.seq (pay_scatter (show Fixed F (fun y : Wrap F => y.1.1.1) by circuit)
    (show Fixed F (fun y : Wrap F × ℕ => y.1.1.2.1 (y.1.1.2.2 (y.1.1.1.2 y.2))) by circuit)
    (show Fixed F (fun y : Wrap F × ℕ => y.1.2 (y.1.1.1.2 y.2)) by circuit)
    (show Fixed F (fun _ : Wrap F => (fun _ _ : ℕ => (0:F))) by circuit)
    h₀ s)

end NR15.Flag.Aux.Brine
