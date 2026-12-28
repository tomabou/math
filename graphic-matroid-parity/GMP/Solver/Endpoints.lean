import GMP.Solver.Certificate

/-!
# Coverage of the raw input specification

The endpoints may be given directly, without supplying a graph object
or any closure data. The array determines the number of pairs. The
decoder is used only to state the property of a valid raw input.
-/

namespace GMP.Endpoints

open GMP.Reduction.ArrayCode (load load_eq raw atSlot encode_at encode_size)
variable {n m : ℕ} {a : Array ℕ}

/-- Four consecutive in-range cells for each label. -/
def Valid (n m : ℕ) (a : Array ℕ) : Prop :=
  a.size = 4*m ∧ ∀ i : Fin (4*m), load a i < n

instance (n m : ℕ) (a : Array ℕ) : Decidable (Valid n m a) := by
  unfold Valid
  infer_instance

def read (h : Valid n m a) (j : ℕ) (hj : j < 4*m) : Fin n :=
  ⟨load a j,h.2 ⟨j,hj⟩⟩

def graph (h : Valid n m a) : Instance (Fin n) (Fin m) :=
  ⟨fun (p,b) => if b then
    (read h (4*p.val+2) (by omega),read h (4*p.val+3) (by omega))
    else (read h (4*p.val) (by omega),read h (4*p.val+1) (by omega))⟩

theorem encode_valid (G : Instance (Fin n) (Fin m)) : Valid n m (encode G).2 := by
  refine ⟨encode_size G,?_⟩
  intro j
  let p : Fin m := ⟨j.val/4,by omega⟩
  have eq : j.val = 4*p.val+j.val%4 := by unfold p; dsimp; omega
  have entry := encode_at G p (by omega : j.val%4 < 4)
  rw [← eq] at entry
  rw [entry]
  unfold atSlot raw Reduction.ArrayCode.pairIndex Reduction.ArrayCode.edgeIndex
  split_ifs <;> exact Fin.isLt _

theorem roundtrip (h : Valid n m a) : encode (graph h) = (n,a) := by
  refine Prod.ext rfl ?_
  refine Array.ext (by rw [encode_size,h.1]) ?_
  intro i hi hi'
  rw [← load_eq hi,← load_eq hi']
  have size : i < 4*m := Nat.lt_of_lt_of_eq (show i < a.size from hi') h.1
  let p : Fin m := ⟨i/4,by omega⟩
  have eq : i = 4*p.val+i%4 := by unfold p; dsimp; omega
  have val := encode_at (graph h) p (by omega : i%4 < 4)
  rw [← eq] at val
  rw [val]
  simp only [atSlot,raw,Reduction.ArrayCode.pairIndex,Reduction.ArrayCode.edgeIndex,graph,read,
    Bool.false_eq_true,ite_false,ite_true]
  split_ifs <;> congr 1 <;> omega

theorem graph_encode (G : Instance (Fin n) (Fin m)) :
    graph (encode_valid G) = G := by
  suffices same : (graph (encode_valid G)).edge = G.edge by
    cases G
    exact congrArg Instance.mk same
  funext i
  rcases i with ⟨p,b⟩
  have slot (j : ℕ) (hj : j < 4) := encode_at G p hj
  cases b
  · refine Prod.ext (Fin.ext (slot 0 (by decide))) (Fin.ext (slot 1 (by decide)))
  exact Prod.ext (Fin.ext (slot 2 (by decide))) (Fin.ext (slot 3 (by decide)))

end GMP.Endpoints
