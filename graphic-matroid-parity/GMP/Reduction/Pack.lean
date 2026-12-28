import GMP.Reduction.Index
import GMP.Preprocess

/-!
# From the survivor list to a dense problem with the original objective

Runtime dimensions are read from the numbering arrays. Looking up an
endpoint requires only the original label, the input endpoint, and its
inverse vertex number. The specification using finset order isomorphisms
does not occur in this computation.
-/

namespace GMP.Reduction

open Instance Finset

variable {n m : ℕ} (G : Instance (Fin n) (Fin m))

def endpoints (p : Fin m) :=
  [(G.edge (p,false)).1,(G.edge (p,false)).2,(G.edge (p,true)).1,(G.edge (p,true)).2]

theorem mem_endpoints {v : Fin n} :
    v ∈ (keep G).val.flatMap (endpoints G) ↔ v ∈ G.active := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨p,hp,hv⟩
    have h := (mem_keep G).mp hp
    simp only [endpoints,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact G.active_left h false
    · exact G.active_right h false
    · exact G.active_left h true
    · exact G.active_right h true
  · intro hv
    rcases mem_union.mp hv with h|h
    · obtain ⟨⟨p,b⟩,hp,rfl⟩ := mem_image.mp h
      exact ⟨p,(mem_keep G).mpr (mem_positions.mp hp),by cases b <;> simp [endpoints]⟩
    · obtain ⟨⟨p,b⟩,hp,rfl⟩ := mem_image.mp h
      exact ⟨p,(mem_keep G).mpr (mem_positions.mp hp),by cases b <;> simp [endpoints]⟩

theorem endpoints_length (ps : List (Fin m)) :
    (ps.flatMap (endpoints G)).length = 4*ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons,List.length_append,ih]
    change 4 + _ = _
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm]

structure Data where
  labels : Index m
  vertices : Index n
  labels_ok : labels.Correct G.retained
  vertices_ok : vertices.Correct G.active

/-- A single shared list of original surviving IDs. -/
def prepare : Data G :=
  let xs := (keep G).val
  ⟨Index.make xs,Index.make (xs.flatMap (endpoints G)),
    Index.make_correct fun _ => mem_keep G, Index.make_correct fun _ => mem_endpoints G⟩

namespace Data

variable {G} (d : Data G)

def label (i : Fin G.retained.card) : Fin m := d.labels_ok.from i

def embed : Fin G.retained.card ↪ Fin m :=
  ⟨d.label,by
    intro i j he
    simp only [label,Index.Correct.from_eq] at he
    exact (G.retained.orderEmbOfFin rfl).injective he⟩

theorem embed_eq : d.embed = G.pack.label := by
  ext i
  exact congrArg Fin.val (d.labels_ok.from_eq i)

theorem retained (i) : d.label i ∈ G.retained := by
  rw [label,d.labels_ok.from_eq]
  exact G.retained.orderEmbOfFin_mem rfl i

def reduced : Instance (Fin G.active.card) (Fin G.retained.card) :=
  ⟨fun e =>
    let p := d.label e.1
    let x := G.edge (p,e.2)
    (d.vertices_ok.to ⟨x.1,G.active_left (d.retained _) _⟩,
      d.vertices_ok.to ⟨x.2,G.active_right (d.retained _) _⟩)⟩

theorem reduced_eq : d.reduced = G.pack.reduced := by
  unfold reduced
  congr 1
  funext e
  simp only [Index.Correct.to_eq]
  have eq : (⟨d.label e.1,d.retained e.1⟩ : ↥G.retained) =
      G.retained.orderIsoOfFin rfl e.1 := Subtype.ext (d.labels_ok.from_eq e.1)
  change Prod.map _ _ (G.activeEdge ⟨d.label e.1,d.retained e.1⟩ e.2) = _
  rw [eq]

end Data

abbrev Solver := ∀ a b : ℕ, Instance (Fin a) (Fin b) → Finset (Fin b)

/-- Cast away only the equality proof for source and target dimensions. -/
def call (f : Solver) (a b : ℕ) (ha : a = n) (hb : b = m)
    (H : Instance (Fin n) (Fin m)) : Finset (Fin m) :=
  cast (congrArg (fun x => Finset (Fin x)) hb)
    (f a b (cast (congrArg₂ (fun x y => Instance (Fin x) (Fin y)) ha.symm hb.symm) H))

theorem call_eq (f : Solver) (a b : ℕ) (ha : a = n) (hb : b = m)
    (H : Instance (Fin n) (Fin m)) : call f a b ha hb H = f n m H := by
  cases ha
  cases hb
  rfl

def solve (f : Solver) : Finset (Fin m) :=
  let d := prepare G
  if d.labels.original.size = 0 then ∅ else
    (call f d.vertices.original.size d.labels.original.size
      d.vertices_ok.size d.labels_ok.size d.reduced).map d.embed

theorem solve_eq (f : Solver) : solve G f = G.preprocess f := by
  simp only [solve,call_eq,Data.reduced_eq,Data.embed_eq,(prepare G).labels_ok.size,
    preprocess,Packing.lift]

end GMP.Reduction
