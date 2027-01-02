import NR53.TapeFold

/-! The body may use bounds proved for names actually in the input
tape. Its raw parameter contains only the current identifier. -/
set_option autoImplicit false
namespace NR53.Tape
open Finset
variable {V : Type} {F : Type} [Field F] [DecidableEq F]
    {I : Type*} {T : I → ℝ}

variable {Y X : Type}

abbrev Read (p : I → Ids) := Tick (fun i => (p i).1)
def cell (p : I → Ids) (j : Read p) := (p j.1).2 j.2.val

theorem paid_each {a : I → X} {ids : I → Ids} {z : I → Y} {f : I → Y → ℕ → Y}
    {U : I → ℝ} (h : Budget T) (g : Budget U)
    (src : Paid F a ids T) (beginning : Paid F a z T)
    (limit : ∀ i, ((ids i).1:ℝ)*U i ≤ T i)
    (step : Paid F (fun j : Read ids × Y => (a j.1.1,j.2,cell ids j.1))
      (fun j => f j.1.1 j.2 (cell ids j.1)) (fun j => U j.1.1)) :
    Paid F a (fun i => fold (f i) (z i) (ids i)) T := by
  let s := fun i => scan (z i) (fun k v => f i v ((ids i).2 k))
  apply (Paid.input.pair src).seq
  apply Paid.loop (s := s) (n := fun i => (ids i).1) h g 1 (by simpa using limit)
    Paid.input.snd.fst (Paid.input.fst.seq beginning)
  let J := Read ids
  have p := Paid.input (F := F) (T := fun j : J => U j.1)
    (a := fun j : J => (((a j.1,ids j.1),j.2.val),s j.1 j.2.val))
  have cell := (p.fst.fst.snd.snd.pair p.fst.snd).thenFixed
    (Fixed.left.get Fixed.right) (fun j => g j.1)
  exact (p.fst.fst.fst.pair (p.snd.pair cell)).seq (step.pull
    (fun j : J => (j,s j.1 j.2.val)))

end NR53.Tape
