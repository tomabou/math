import NR15.Canvas.Extras

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Canvas

open NR53 NR53.Postorder NR53.Postorder.Split NR53.Postorder.Split.Pages
open NR53.Postorder.Split.Pages.Compressed NR53.Phys NR53.Phys.Bands Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {w : Nested.Grove} {i j k n h t r l d c D m : ℕ} {s : ℝ}
  {x : Postorder.Job F} {lit : Mem Bool} {U : List (Fin x.width)}

theorem grant (u : OpenInput lit x U)
    (z : Allowance (lit,x) U.length n h D m) :
    CanvasGrants (1/4) (lit,x) U.length D m (bill n h U.length) := by
  let y := (passOf (lit,x)).1
  let w := y.shape
  have a : w.width = x.width := rfl
  have c : w.count ≤ runs #(rowSet x.width lit) U.length := u.result.2
  obtain ⟨π,K,t,_⟩ := u.licensed
  have l : #w.live = U.length := t.live
  have b : slots #(rowSet x.width lit) U.length ≤ h*h := z.rank
  have f : x.width + 2*runs #(rowSet x.width lit) U.length + 1 ≤ n := z.size
  apply canvas_grants u
  · unfold slots runs at b
    exact overhead (by omega) z.expand (by omega) z.entries (by omega)
  · refine pass (x:=y) ⟨?_,?_,z.height,z.cap⟩ l.le
    · change #w.live + 2*w.count + 1 ≤ h*h
      unfold slots at b; omega
    · change w.width+2*w.count+1 ≤ n
      omega

open NR53.Phys.Reader.Collect.Balance

variable {H N M : ι → ℕ} {A : ι → Operand F}
theorem paid (A : ι → Operand F) (Z : ∀ i, List (Fin (A i).2.width))
    (u : ∀ i, OpenInput (A i).1 (A i).2 (Z i))
    (S : ι → Mem (Front.Pile F)) (D : ι → ℕ)
    (g : ∀ i, Uses (A i).2.width (A i).2.1 (S i))
    (r : ∀ i, Bounded (S i) (A i).2.width (M i))
    (z : ∀ i, Allowance (A i) (Z i).length (N i) (H i) (D i) (M i)) :
    Paid F (fun i => (thin (A i),S i)) (fun i => shortOutput (A i))
      (fun i => bill (N i) (H i) (Z i).length) :=
  canvas_piles (by norm_num : (0:ℝ) < 1/4) A Z u S D M g r (fun i => (z i).depth)
    (fun i => grant (u i) (z i))


end NR15.Canvas
