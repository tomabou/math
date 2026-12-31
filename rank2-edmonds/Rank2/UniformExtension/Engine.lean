import Rank2.UniformExtension.Play

/-! Structural evaluation over the supplied first-order tape. Linear
overhead is paid per traversed constructor, including controls whose
scalar program has zero arithmetic cost. A true branch evaluates only
its selected subtree. -/
set_option autoImplicit false
namespace Rank2.UniformExtension.Virtual
open UniformMM

variable {K : Type} [Field K] [DecidableEq K]

def run (n : ℕ) (K : Type) [Field K] [DecidableEq K] :
    {A : Shape} → {Y : Yield} → Tape A Y → Repr n K A → Act n K (Repr n K Y.shape)
  | _, _, .arg, x => give x
  | _, _, .fst, x => give x.1
  | _, _, .snd, x => give x.2
  | _, _, .seq p q, x => chain (run n K p x) (run n K q)
  | _, _, .pair p q, x =>
      chain (run n K p x) fun a => chain (run n K q x) fun b => give (a,b)
  | _, _, .zero, _ => lit false
  | _, _, .keep p q, x => chain (run n K p x) fun a => run n K q (x,a)
  | _, _, .one, _ => lit true
  | _, _, .flag b, _ => give b
  | _, _, .number j, _ => give j
  | _, _, .plus p q, x =>
      chain (run n K p x) fun a => chain (run n K q x) fun b => give (a+b)
  | _, _, .minus p q, x =>
      chain (run n K p x) fun a => chain (run n K q x) fun b => give (a-b)
  | _, _, .le p q, x =>
      chain (run n K p x) fun a => chain (run n K q x) fun b => give (decide (a ≤ b))
  | _, _, .isZero p, x => chain (run n K p x) probe
  | _, _, .cond p q r, x =>
      chain (run n K p x) fun b => if b then run n K q x else run n K r x
  | _, _, .op o p q, x =>
      chain (run n K p x) fun a => chain (run n K q x) fun b => bin o a b
  | _, _, .fetch p i, x => chain (run n K p x) fun a => give (a.get i)
  | _, _, .nil, _ => give #v[]
  | _, _, .snoc ps q, x =>
      chain (run n K ps x) fun a => chain (run n K q x) fun b => give (a.push b)
  | _, _, .tab ps, x => toll (run n K (Y:=.rows _ _) ps x)

end Rank2.UniformExtension.Virtual
