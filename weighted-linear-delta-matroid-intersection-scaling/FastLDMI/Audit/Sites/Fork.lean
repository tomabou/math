import FastLDMI.Audit.Sites.Descriptor
import FastLDMI.Arms.DNS.Cut

/-!
A split partitions the old list in one scan. Its readiness is independent
of correctness of the mark, of the matrix, and even of what the search
returned. Swapping smaller and larger lists preserves this invariant.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.DNS

theorem Ready.filter {l : List V} (a : Ready d l) (p : V → Bool) :
    Ready d (l.filter p) := by
  have b : (l.filter p).toFinset ⊆ l.toFinset := by
    intro x u
    simp only [List.mem_toFinset,List.mem_filter] at *
    exact u.1
  unfold Ready
  rw [order_filter d b,← a]
  apply List.filter_congr
  intro x y
  simp [y]

theorem ordered_ready {l : List V} (a : Ready d l) (r : List V) :
    Ready d (ordered l r).result.1 ∧ Ready d (ordered l r).result.2 := by
  let t := (markList l r).result
  have e := partitionRows_eq t t (fun i => !t i) l (fun _ _ => rfl) (fun _ _ => rfl)
  unfold ordered
  dsimp only
  rw [e]
  split
  · exact ⟨a.filter _,a.filter _⟩
  exact ⟨a.filter _,a.filter _⟩

variable [DecidableEq K]

theorem cut_ready {l xs : List V} {mate : V → V} {v : V} {T : Seg V}
    {c : Measured (Fork V K)} (a : Ready d l)
    (z : c = cut B mate xs k v l T) :
    Ready d c.result.left ∧ Ready d c.result.right := by
  subst c
  exact ordered_ready a (doubled B mate (l.headD v) l k 1 T).result.2

end FastLDMI.Audit.Sites
