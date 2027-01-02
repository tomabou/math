import NR53.Amortized

/-! Tabulation with a separate scalar bound for each entry. -/
set_option autoImplicit false
namespace NR53
open Finset
variable {I : Type*} {X Y F : Type} [Field F] [DecidableEq F]
variable {a : I → X} {n : I → ℕ} {T : I → ℝ} {U : I → ℕ → ℝ}

theorem Paid.sumTab {base : I → Y} {f : I → ℕ → Y}
    (ht : Budget T) (hu : ∀ i j, j < n i → 1 ≤ U i j) (k : ℕ)
    (bound : ∀ i, (∑ j ∈ range (n i), U i j) ≤ k * T i)
    (count : Paid F a n T) (init : Paid F a base T)
    (value : Paid F (fun j : Tick n => (a j.1,j.2.val))
      (fun j => f j.1 j.2.val) (fun j => U j.1 j.2.val)) :
    Paid F a (fun i => tab (base i) (n i) (f i)) T := by
  let s := fun i l => tab (base i) l (f i)
  apply Paid.amortized (s := s) ht hu k bound count
  · exact (init.thenFixed Fixed.var.empty ht).congr (by
      intro i; funext j; simp [s])
  · have u : Budget (fun j : Tick n => U j.1 j.2.val) := fun j => hu j.1 j.2.val j.2.isLt
    let arg := fun j : Tick n => ((a j.1,j.2.val),s j.1 j.2.val)
    have h := Paid.input (F := F) (a := arg) (T := fun j => U j.1 j.2.val)
    have v := (h.snd.pair h.fst.snd).pair (h.fst.seq value)
    have fix := Fixed.var (F := F) (X := (Mem Y × ℕ) × Y)
    exact (v.thenFixed (fix.fst.fst.put fix.fst.snd fix.snd) u).congr
      (fun j => tab_succ _ _ _)

end NR53
