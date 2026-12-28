import GMP.Queries.Stack.Enter
import GMP.Queries.Leaf.Index

/-!
# Supplying the coordinates of the actual rows

The slot of a marked occurrence need not be its slot one level up.
The supply procedure always enumerates the input pool of the
current layer, copying only the pool slot and original item.
-/

namespace GMP.Queries.Supply

open GMP.Cost GMP.Structures.Generation GMP.Structures.Mutations Keys.Index
open Anchor (Item Entry Entries Tuple)
open Keys (Bit)

abbrev Labeler (Z A : Type) (d : ℕ) := Leaf.Template (Item A) Z (Tuple (d+1))

variable {A Z : Type} {d M c : ℕ} {v : Pool.Data (Item A)} {z : Z}
  {f : Item A → Tuple (d+1)} {p : Labeler Z A d} {x : Multiset (Row (Item A))}

def annotate (f : Item A → Tuple (d+1)) (r : Row (Item A)) : Entry A d :=
  (r.1,r.2,f r.2)

def apply (p : Labeler Z A d) : WithState Z (Row (Item A)) (Entry A d) :=
  fun s =>
    let v := frame p (s.2,s.1,s.2.2)
    ((v.1.2.1,v.1.1.1,v.1.1.2,v.1.2.2),v.2)

def blank (b : A) (d : ℕ) : Entry A d := (0,(0,b),Anchor.zero (d+1))

def fill (b : A) (p : Labeler Z A d) (s : Pool.Data (Item A) × Z) :=
  applyTo (Pool.atPos (0,b)) (apply p) (blank b d) (s.1.1.1,s)

theorem apply_checked (a : Scalar Bit A) (h : Checked Bit p) : Checked Bit (apply p) := by
  certify_cost

theorem fill_checked (a : Scalar Bit A) (h : Checked Bit p) (b : A) :
    Checked Bit (fill b p) := by
  certify_cost [applyTo_checked (Anchor.entry_scalar a d) (blank b d)
    (Pool.at_checked (.pair .index a) (0,b)) (apply_checked a h)]

def Writes (p : Labeler Z A d) (z : Z) (x : Multiset (Row (Item A)))
    (f : Item A → Tuple (d+1)) (c : ℕ) :=
  ∀ i ∈ x.map Prod.snd, (p (z,i)).1 = (z,f i) ∧ (p (z,i)).2 ≤ c

theorem Writes.fill (a : Writes p z x f c) (l : Legal M x) (pool : Pool.Valid M v x) (b : A) :
    let y := Supply.fill b p (v,z)
    y.1.1 = (v,z) ∧ Anchor.rows b d y.1.2 x.card = x.map (annotate f) ∧
    y.2 ≤ 3+x.card*(4+c+8) := by
  have maps : Mapped (apply p) z x (annotate f) c := by
    intro r hr
    obtain ⟨e,h⟩ := a _ (Multiset.mem_map.mpr ⟨_,hr,rfl⟩)
    simp only [apply,frame,e]
    exact ⟨rfl,h⟩
  have src : collect (Pool.atPos (0,b)) v v.1.1 = x := pool.list l (0,b)
  have r := maps.run src (fun i _ => (Pool.at_cost (0,b) v i).le) (blank b d)
  have size := pool.slots.card
  refine ⟨r.1,?_,?_⟩
  · rw [← size]
    exact r.2.1
  · exact r.2.2.trans_eq (by rw [size])

theorem preserves (f : Item A → Tuple (d+1)) (x : Multiset (Row (Item A))) :
    (x.map (annotate f)).map Anchor.strip = x := by
  rw [Multiset.map_map]
  exact Multiset.map_id _

theorem legal (f : Item A → Tuple (d+1)) (l : Legal M x) :
    Legal M (x.map (annotate f)) := by
  constructor
  · rw [Multiset.map_map]; exact l.distinct
  · intro a h
    obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp h
    exact l.good _ hj

end GMP.Queries.Supply
