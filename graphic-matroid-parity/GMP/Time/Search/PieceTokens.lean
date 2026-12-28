import GMP.Time.Search.PieceRead

/-!
# The four marked ranks of each registration, with all multiplicities
-/

namespace GMP.Search.Wire.Piece

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open GMP.Search.Indexing Vectors
open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d z t : ℕ} {k : TypeId} {y : Pattern}  {q : Ink} {x : ℕ}  {m : Canopy.Store} {b : VEB.Index} {c f n : ℕ} {p l : Piece} {v : Mini.Kit} {r : Array2}

def token (z : Store × Piece) : Run Four :=
  let i := z.2.2.2.1.2
  Cost.branch (ret z.2.2.1)
    (fun _ => ret (i,i,i,i)) (fun _ => marksRead (z.1,z.2.2.2.2.2))

theorem token_expr : Expr Bit token := by certify_cost [marksRead_checked]

theorem token_spec (s : Store) (p : Piece) :
    (token (s,p)).1 = p.tokens s ∧ (token (s,p)).2 ≤ 13 := by
  simp only [token,Cost.branch,ret,tokens,src,rank,path,marksRead_eq]
  by_cases h : p.2.1 = true <;> simp [h]

def unpack (a : Four) := [a.1,a.2.1,a.2.2.1,a.2.2.2]

theorem unpacked {w : Four} {e : ℕ} : e ∈ unpack w ↔ listed w e := by
  simp [unpack,listed]

theorem pointTokens (h : p.src = true) (s : Store) (i : ℕ) :
    item (p.tokens s) i = p.rank := by
  simp only [tokens,h,ite_true,item]
  split_ifs <;> rfl

theorem pathTokens (h : p.src = false) (s : Store) :
    p.tokens s = marks s p.path := by simp [tokens,h]

theorem Valid.tidy (w : Valid a N p) (g : Incidence a.board N) :
    contained N (p.tokens a.board) := by
  intro t _
  cases h : p.src with
  | true => rw [pointTokens h]; exact w.rank
  | false =>
    rw [pathTokens h]
    exact mark_valid g w.ink (item_listed ..)

def seen (a : Site) (i : ℕ) (p : Piece) := marked a.board a.tree (p.tokens a.board) i

def stays (a : Site) (i : ℕ) (p : Piece) := a.large i ∧ seen a i p

theorem seen_point (h : p.src = true) :
    seen a i p ↔ regionAt a.board a.tree i p.rank := by
  simp only [seen,Atlas.marked,noted,pointTokens h]
  exact ⟨fun ⟨_,_,m⟩ => m,fun m => ⟨0,by decide,m⟩⟩

theorem stays_path (h : p.src = false) : stays a i p ↔ a.held p.path i := by
  unfold stays seen Site.held Site.markedAt
  rw [pathTokens h,and_comm]

def take (a : Site) (i : ℕ) (e : ℕ) := (punctured a.board (a.place i) e).1

def spots (a : Site) (i : ℕ) (p : Piece) :=
  (unpack (p.tokens a.board)).filter (take a i)

theorem take_iff {e : ℕ} : take a i e = true ↔ regionAt a.board a.tree i e :=
  (punctured_spec _ e _ e le_rfl).1

theorem spots_le (a : Site) (i : ℕ) (p : Piece) : (spots a i p).length ≤ 4 :=
  List.length_filter_le ..

theorem spots_pos :
    0 < (spots a i p).length ↔ seen a i p := by
  rw [List.length_pos_iff_exists_mem]
  simp only [spots,List.mem_filter,unpacked,take_iff]
  constructor
  · rintro ⟨e,t,r⟩
    obtain ⟨j,h,rfl⟩ := list_item t
    exact ⟨j,h,r⟩
  rintro ⟨j,_,m⟩
  exact ⟨_,item_listed _ j,m⟩

end GMP.Search.Wire.Piece

