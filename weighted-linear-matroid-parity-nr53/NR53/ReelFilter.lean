import NR53.ReelRemap

/-! Stable selection from a coded list by a scalar predicate with fixed cost. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Reel
open Finset
variable {V X Y F Z : Type} [Field F] [DecidableEq F]
    {I : Type*} {T : I → ℝ}
    {x : X} {e : V → X} {u v : List V} {p : V}

variable {D : I → Type} {l : ∀ i, List (D i)} {f : ∀ i, D i → X}
    {a : I → Z} {r : ∀ i, List (D i) → Y} {d : I → X} {U : I → ℕ → ℝ}

theorem filter {m : ∀ i, D i → Bool} {ok : Z × X → Bool} {x : X}
    (h : Budget T) (cap : ∀ i, ((l i).length:ℝ) ≤ T i)
    (data : Paid F a (fun i => image x (f i) (l i)) T)
    (zero : Fixed F (fun _ : Z => x)) (test : Fixed F ok)
    (spec : ∀ i p, p ∈ l i → ok (a i,f i p) = m i p) :
    Paid F a (fun i => image x (f i) ((l i).filter (m i))) T := by
  apply linear (r := fun i u => image x (f i) (u.filter (m i))) h cap data
    (((fixed_nil zero).paid _ h).congr (fun _ => by simp))
  let z := Fixed.var (F := F) (X := Z × X × Data X)
  let p := z.fst.pair z.snd.fst
  apply (((p.seq test).branch (fixed_push z.snd.fst z.snd.snd) z.snd.snd).paid _
    (fun _ => le_rfl)).congr
  intro j
  rw [List.filter_cons,spec _ _ (current_mem j)]
  cases m j.1 (current j) <;> simp [image_cons]

end NR53.Reel
