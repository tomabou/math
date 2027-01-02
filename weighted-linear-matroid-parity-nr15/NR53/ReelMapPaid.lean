import NR53.ReelFold

/-! Mapping with a charged inner routine. Its charge is uniform within each input list and may depend on the list's enclosing instance. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Reel
open Finset
variable {V X Y F Z : Type} [Field F] [DecidableEq F]
    {I : Type*} {T : I → ℝ}
    {x : X} {e : V → X} {u v : List V} {p : V}

variable {D : I → Type} {l : ∀ i, List (D i)} {f : ∀ i, D i → X}
    {a : I → Z} {d : I → X} {W : I → ℝ}
    {C : I → Type} {e' : ∀ i, C i → Y} {y : Y}

theorem mapPaid {m : ∀ i, D i → C i}
    (h : Budget T) (b : Budget W) (k : ℕ)
    (cap : ∀ i, ((l i).length:ℝ) * W i ≤ k*T i)
    (data : Paid F a (fun i => image (d i) (f i) (l i)) T)
    (zero : Fixed F (fun _ : Z => y))
    (act : Paid F (fun j : Place l => (a j.1,f j.1 (current j)))
      (fun j => e' j.1 (m j.1 (current j))) (fun j => W j.1)) :
    Paid F a (fun i => image y (e' i) ((l i).map (m i))) T := by
  refine fold (r := fun i u => image y (e' i) (u.map (m i))) (U := fun i _ => W i)
    h (fun i _ _ => b i) k (by simpa using cap) data
    (((fixed_nil zero).paid _ h).congr (fun _ => by simp)) ?_
  let z := Fixed.var (F := F) (X := Z × X × Data Y)
  have low : Budget (fun j : Place l => W j.1) := fun _ => b _
  have s := ((z.fst.pair z.snd.fst).paid
    (fun j : Place l => (a j.1,f j.1 (current j),image y (e' j.1) ((back j).map (m j.1)))) low).seq act
  apply ((s.pair Paid.input.snd.snd).thenFixed (fixed_push Fixed.var.fst Fixed.var.snd) low).congr
  intro j
  rw [List.map_cons,image_cons]

abbrev Member (l : ∀ i, List (D i)) := Σ i, {p // p ∈ l i}

theorem mapOn {m : ∀ i, D i → C i}
    (h : Budget T) (b : Budget W) (k : ℕ)
    (cap : ∀ i, ((l i).length:ℝ) * W i ≤ k*T i)
    (data : Paid F a (fun i => image (d i) (f i) (l i)) T)
    (zero : Fixed F (fun _ : Z => y))
    (act : Paid F (fun j : Member l => (a j.1,f j.1 j.2.val))
      (fun j => e' j.1 (m j.1 j.2.val)) (fun j => W j.1)) :
    Paid F a (fun i => image y (e' i) ((l i).map (m i))) T := by
  exact mapPaid h b k cap data zero (act.pull (fun j : Place l => ⟨j.1,current j,current_mem j⟩))

end NR53.Reel
