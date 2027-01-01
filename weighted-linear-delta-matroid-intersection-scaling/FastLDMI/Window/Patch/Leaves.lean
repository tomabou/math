import FastLDMI.Window.Patch.Copy
import FastLDMI.Grove.Stage

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Motion Conform Canopy
noncomputable section
namespace Patch
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {E J t : Finset V} {m σ : V → V} {owner : V → Option V} {q : V → ℤ}
  {l u θ c : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e d : ℕ}
  {C R T : V → Prop} {a : V → Twig V K} {p p' : Twig V K}
  {D : Decision V K} {order : List V} {b₀ : Bed V K}

/-- Every pair uses a different pair of columns, yet its row
address map can be shared with all other pairs: the two addresses
say whether the column is the hub of its own component. -/
def address (m : V → V) (j : V) : Fin 2 := if m j = j then 0 else 1

def leaf (mate : V → V) (x : Store V K) (D : Decision V K) : Matrix V V K :=
  Matrix.of fun i j =>
    let h := x.m i
    let k := if address x.m j = 0 then h else mate h
    revise mate x D i k

def prolong (mate : V → V) (x : Store V K) (D : Decision V K) (u : ℤ) (p : Twig V K) :=
  Grove.prolong (leaf mate x D) (Grove.row x D) u p

theorem leaf_cell (v : Tier.Cache P Y All x L)
    (e : x.nodes h = .pair A B) (y : x.m h = h)
    (p : x.m i = h) (w : x.m j = h) (D : Decision V K) :
    leaf P.mate x D i j = revise P.mate x D i j := by
  have a := v.stored h trivial
  rw [y,e] at a
  cases a with
  | pair b t =>
    have r : j = h ∨ j = P.mate h := (t.two j).mp ⟨trivial,w⟩
    rw [leaf,Matrix.of_apply]
    by_cases n : h = j
    · simp [address,p,w,n]
    simp [address,p,w,n,← r.resolve_left (Ne.symm n)]

theorem prolong_copy (v : Tier.Cache P Y All x L) (y : x.m h = h) (D : Decision V K)
    (u : ℤ) : Copy (fun i => x.m i = h)
      (longer D.row u (revise P.mate x D) h (x.nodes h))
      (prolong P.mate x D u (x.nodes h)) := by
  cases e : x.nodes h with
  | point => exact .same _
  | pair A B => exact .pair fun i j p r => leaf_cell v e y p r D
  | fork l f b a => exact .fork (fun _ p => Grove.row_eq e p D) (fun _ _ _ _ => rfl)

end Patch

end
end FastLDMI.Gliding
