import NR15.WP.Scan

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


theorem fixed_empty : Fixed F (fun _ : X => empty F) :=
  ((Fixed.num 0).pair (.num 0)).pair (Fixed.lit 0).empty

theorem fixed_add : Fixed F (fun w : Vector F × ℕ × F => add w.1 w.2.1 w.2.2) := by
  circuit

variable {input : I → X} {T : I → ℝ} {size : X → ℕ} {idAt : X × ℕ → ℕ}
  {f : X × ℕ → F}

def run (size : X → ℕ) (idAt : X × ℕ → ℕ) (f : X × ℕ → F) (x : X) :=
  collect (fun i => idAt (x,i)) (fun i => f (x,i)) (size x)

theorem pay_run (fs : Fixed F size) (fi : Fixed F idAt) (ff : Fixed F f)
    (b : Budget T) (l : ∀ i, (size (input i):ℝ) ≤ T i) :
    Paid F input (fun i => run size idAt f (input i)) T := by
  let n (i : I) := size (input i)
  let s (i : I) := collect (fun j => idAt (input i,j)) (fun j => f (input i,j))
  have a : Fixed F (fun x : (X × ℕ) × Vector F =>
      add x.2 (idAt x.1) (f x.1)) := by
    exact (Fixed.var.snd.pair ((Fixed.var.fst.seq fi).pair (Fixed.var.fst.seq ff))).seq fixed_add
  refine Paid.loop (s:=s) (n:=n) (U:=fun _ => 1) b (fun _ => le_rfl) 1
    (by simpa [n] using l) (fs.paid _ b) (fixed_empty.paid _ b) ?_
  exact a.paid _ (fun _ => le_rfl)

theorem quick_run (fs : Fixed F size) (fi : Fixed F idAt) (ff : Fixed F f) :
    Quick F size (run size idAt f) :=
  pay_run fs fi ff (Quick.unit _) fun _ => le_add_of_nonneg_right zero_le_one

end NR15.WP
