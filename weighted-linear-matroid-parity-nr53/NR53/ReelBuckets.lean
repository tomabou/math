import NR53.ReelFold

/-! Bucket lists indexed by a numerical key computed from the input. A single pass builds every bucket, including those not subsequently queried. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Reel
open Finset
variable {V X Y F Z : Type} [Field F] [DecidableEq F]
    {I : Type*} {T : I → ℝ}
    {x : X} {e : V → X} {u v : List V} {p : V}

variable {D : I → Type} {l : ∀ i, List (D i)} {f : ∀ i, D i → X}
    {a : I → Z} {r : ∀ i, List (D i) → Y} {d : I → X} {U : I → ℕ → ℝ}

theorem buckets {k : ∀ _i, X → ℕ} {key : Z × X → ℕ}
    (h : Budget T) (cap : ∀ i, ((l i).length:ℝ) ≤ T i)
    (data : Paid F a (fun i => image (d i) (f i) (l i)) T)
    (z : Paid F a d T) (b : Fixed F key)
    (eq : ∀ i p, p ∈ l i → key (a i,f i p) = k i (f i p)) :
    Paid F a (fun i => group (d i) (f i) (k i) (l i)) T := by
  have start : Paid F a (fun i => group (d i) (f i) (k i) []) T :=
    (z.thenFixed (fixed_nil Fixed.var).empty h).congr (fun i => by funext; simp [group])
  apply linear (r := fun i => group (d i) (f i) (k i)) h cap data start
  let v := Fixed.var (F := F) (X := Z × X × Mem (Data X))
  let u := (v.fst.pair v.snd.fst).seq b
  apply ((v.snd.snd.put u (fixed_push v.snd.fst (v.snd.snd.get u))).paid _ (fun _ => le_rfl)).congr
  intro j
  rw [eq _ _ (current_mem j)]
  exact group_cons.symm

end NR53.Reel
