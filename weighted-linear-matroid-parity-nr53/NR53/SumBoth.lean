import NR53.TabBoth
import NR53.Amortized

/-! Variable per-iteration time bounds for the two-output array loop. -/
set_option autoImplicit false
namespace NR53
variable {I : Type*} {X Y Z F : Type} [Field F] [DecidableEq F]
variable {a : I → X} {n : I → ℕ} {T : I → ℝ} {U : I → ℕ → ℝ}

theorem Paid.sumBoth {base : I → Y × Z} {f : I → ℕ → Y × Z}
    (s : ℕ) (ht : Budget T) (hu : ∀ i j, j < n i → 1 ≤ U i j) (k : ℕ)
    (bound : ∀ i, (∑ j ∈ Finset.range (n i), U i j) ≤ k * T i)
    (count : Paid F a n T) (init : Paid F a base T)
    (value : Paid F (fun j : Tick n => (a j.1,j.2.val))
      (fun j => f j.1 j.2.val) (fun j => U j.1 j.2.val)) :
    Paid F a (fun i => NR53.tabBoth (base i) s (n i) (f i)) T := by
  let st := fun i j => NR53.tabBoth (base i) s j (f i)
  apply Paid.amortized (s := st) ht hu k bound count
  · exact (init.fst.thenFixed Fixed.var.empty ht |>.pair
      (init.snd.thenFixed Fixed.var.empty ht)).congr (by
      intro i; apply Prod.ext <;> funext j <;> simp [st,NR53.tabBoth,tabFrom])
  · have u : Budget (fun j : Tick n => U j.1 j.2.val) := fun j => hu j.1 j.2.val j.2.isLt
    let arg := fun j : Tick n => ((a j.1,j.2.val),st j.1 j.2.val)
    have h := Paid.input (F := F) (a := arg) (T := fun j => U j.1 j.2.val)
    have v := (h.snd.pair h.fst.snd).pair (h.fst.seq value)
    let t := Fixed.var (F := F) (X := ((Mem Y × Mem Z) × ℕ) × Y × Z)
    let pos := (Fixed.num s).inc t.fst.snd
    exact (v.thenFixed ((t.fst.fst.fst.put pos t.snd.fst).pair
      (t.fst.fst.snd.put pos t.snd.snd)) u).congr (fun j =>
        Prod.ext (tabFrom_next (base j.1).1 s j.2.val (fun i => (f j.1 i).1))
          (tabFrom_next (base j.1).2 s j.2.val (fun i => (f j.1 i).2)))

end NR53
