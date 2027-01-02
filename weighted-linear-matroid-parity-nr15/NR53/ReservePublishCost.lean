import NR53.ReserveOfficeCost
import NR53.ReserveReport

/-! Directory reads cost one search of height k for each of n scalar records. Reselection makes a bounded number of linear passes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ}

open Front
variable {f₁ : ℕ → ℕ}
variable {x : I → X} {p₁ : X → Pane F} {q₁ : X → Index} {y₁ : X → Stick F}
  {k₁ i₁ j₁ : X → ℕ} {a₁ : X → Reply}
variable {o₁ : X → Log F} {x₁ : X → Data F} {d₁ : X → Ids}
  {r₁ : X → Dir} {v₁ : X → Union.Links} {w₁ : X → Header}
variable {B : I → Data F} {R : I → Dir} {K J N P : I → ℕ} {D : I → Ids}
  {Y : I → Stick F} {O : I → Log F} {Q : I → Index}
variable {Z : I → Office F} {z₁ : X → Office F} {A : I → Reply}

theorem paid_header_card (z : Paid F x Z T) (u : Paid F x K T) (a : Paid F x N T)
    (h : Budget T) (e : ∀ i, (K i:ℝ) ≤ T i) :
    Paid F x (fun i => report (Z i) (K i) (N i)) T :=
  (paid_card z u a h e).pair ((z.fst.fst.pair (paid_boss z u a h e)).thenFixed
    (fixed_parent Fixed.left Fixed.right) h).snd

theorem paid_reports (z : Paid F x Z T) (u : Paid F x K T) (h : Budget T)
    (b : ∀ i, ((Z i).1.1.1.1.1:ℝ)*((K i:ℝ)+1) ≤ T i) :
    Paid F x (fun i => finalDesk (Z i) (K i)) T := by
  apply (z.pair u).seq
  have a := Fixed.var (F:=F) (X:=Office F × ℕ)
  let n := fun i => (Z i).1.1.1.1.1
  let s := fun i => ((K i:ℝ)+1)
  have v : Budget s := fun i => by simp [s]
  refine (a.fst.fst.fst.fst.paid _ h).pair ((a.fst.fst.fst.snd.fst.paid _ h).pair
    (((Fixed.num 0).empty.paid _ h).pair ?_))
  apply Paid.tabulate (n:=n) (f:=fun i => report (Z i) (K i)) h v 1 (by simpa using b)
    (a.fst.fst.fst.fst.fst.fst.paid _ h) ((zero_cost (.num 0)).paid _ h)
  have e := Paid.input (F:=F) (a:=fun j : Tick n => ((Z j.1,K j.1),j.2.val))
    (T:=fun j => s j.1)
  exact paid_header_card e.fst.fst e.fst.snd e.snd (fun j => v j.1)
    (fun j => le_add_of_nonneg_right zero_le_one)

theorem paid_publish (z : Paid F x Z T) (d : Paid F x B T) (u : Paid F x K T)
    (h : Budget T) (m : ∀ i, ((B i).1.2:ℝ) ≤ T i)
    (b : ∀ i, ((B i).1.1:ℝ)*((K i:ℝ)+1) ≤ T i) :
    Paid F x (fun i => publish (Z i) (B i) (K i)) T := by
  have a : Paid F x (fun i => rebase (Z i) (B i)) T :=
    ((d.pair z.fst.fst.snd).pair z.fst.snd).pair z.snd
  apply (paid_reports a u h b).seq
  exact reselect_paid _ h m (fun i => (le_mul_of_one_le_right (Nat.cast_nonneg _)
    (show (1:ℝ) ≤ K i+1 by simp)).trans (b i))

end NR53.Reserve
