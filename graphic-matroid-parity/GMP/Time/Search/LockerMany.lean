import GMP.Time.Search.LockerPass
import GMP.Time.Search.Each

/-!
# A whole inherited row by one traversal of the parent list
-/

namespace GMP.Search.Wire.Locker

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open Piece
open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d z t : ℕ} {k : TypeId} {y : Pattern}  {q : Ink} {x : ℕ}  {m : Canopy.Store} {b : VEB.Index} {c f n : ℕ} {p l : Piece} {v : Mini.Kit} {r : Vectors.Array2} {L : List Piece}

attribute [local irreducible] route

def empty : Piece := ((0,0,0,0),false,(null,1),dark,((1,1),(1,1)))

def move (z : Piece × Port) : Run Port := route (z.2,z.1,true)

def scan := Each.run move empty

theorem move_checked : Checked Bit move := by certify_cost [route_checked]
theorem scan_checked : Checked Bit scan := Each.checked piece_scalar move_checked _

def copies (a : Site) (i : ℕ) (S : List Piece) : Relation :=
  fun u v => ∃ p ∈ S, transfer a i p u v

variable (g : Ready a N K H n i m v r) {S : List Piece}
include g

theorem many (h : ∀ p ∈ S, Piece.Valid a N p)
    (L : List Piece) (x : Tickets) (y : Batch) :
    ∃ y' d, Each.applyAll move S (port a m v r i L x y) =
      (port a m v r i (L++keep a i S) (keepNote x a i (keep a i S)) y',d) ∧
      Added y y' (copies a i S) ∧
      d+y'.size+(keepNote x a i (keep a i S)).size ≤ y.size+x.size+17021*S.length := by
  induction S generalizing L x y with
  | nil =>
    rw [keep_nil,keepNote_nil,List.append_nil]
    refine ⟨y,0,rfl,⟨[],by simp,?_,?_⟩,by simp⟩
    · simp
    simp [copies]
  | cons p S ih =>
    obtain ⟨z,c,u,w,a'⟩ := route_spec g (h p List.mem_cons_self) L x y true
    obtain ⟨l,d,e,v,b'⟩ := ih (fun x t => h x (List.mem_cons_of_mem p t))
      (L++keep a i [p]) (keepNote x a i (keep a i [p])) z
    have q : keep a i (p::S) = keep a i [p] ++ keep a i S := keep_append a i [p] S
    rw [q,keepNote_append,← List.append_assoc]
    refine ⟨l,c+d+1,?_,w.join v ?_,?_⟩
    · simp only [Each.applyAll,Cost.bind,move,u,e]
    · intro u v
      simp [copies,added]
    rw [List.length_cons]
    omega

theorem scan_spec (h : ∀ p ∈ S, Piece.Valid a N p) (x : Tickets) (y : Batch) :
    ∃ y' d, scan (S.toArray,port a m v r i [] x y) =
      ((S.toArray,port a m v r i (keep a i S) (keepNote x a i (keep a i S)) y'),d) ∧
      Added y y' (copies a i S) ∧
      d+y'.size+(keepNote x a i (keep a i S)).size ≤ y.size+x.size+4+17024*S.length := by
  obtain ⟨z,d,t,v',b'⟩ := many g h [] x y
  refine ⟨z,d+4+3*S.length,?_,v',by omega⟩
  simp only [scan,Each.run_eq,List.size_toArray,t,List.nil_append]

end GMP.Search.Wire.Locker

