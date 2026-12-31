import NR53.ReelFold

/-! The first accepted item is computed by a right fold over all the listed entries. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Reel
open Finset
variable {V X Y F Z : Type} [Field F] [DecidableEq F]
    {I : Type*} {T : I → ℝ}
    {x : X} {e : V → X} {u v : List V} {p : V}

variable {D : I → Type} {l : ∀ i, List (D i)} {f : ∀ i, D i → X}
    {a : I → Z} {r : ∀ i, List (D i) → Y} {d : I → X} {U : I → ℕ → ℝ}

abbrev Opt (Y : Type) := Bool × Y
def option (x : X) (f : V → X) (v : Option V) : Opt X :=
  (v.isSome,(v.map f).getD x)

theorem option_cases (f : V → X) (q : V → Bool) (x : X) (p : V) (l : List V) :
    option x f ((p::l).find? q) =
      if q p then (true,f p) else option x f (l.find? q) := by
  cases h : q p <;> simp [option,h]

theorem paid_find {q : ∀ i, D i → Bool} {test : Z × X → Bool}
    (h : Budget T) (cap : ∀ i, ((l i).length:ℝ) ≤ T i)
    (data : Paid F a (fun i => image (d i) (f i) (l i)) T)
    (z : Paid F a d T) (g : Fixed F test)
    (eval : ∀ i y, y ∈ l i → test (a i,f i y) = q i y) :
    Paid F a (fun i => option (d i) (f i) ((l i).find? (q i))) T := by
  have start := ((Fixed.bit false).paid a h).pair z
  apply linear (r := fun i xs => option (d i) (f i) (xs.find? (q i))) h cap data start
  let v := Fixed.var (F := F) (X := Z × X × Opt X)
  let p := (v.fst.pair v.snd.fst).seq g
  apply ((p.branch ((Fixed.bit true).pair v.snd.fst) v.snd.snd).paid _
    (fun _ => le_rfl)).congr
  intro j
  rw [option_cases,eval _ _ (current_mem j)]

end NR53.Reel
