import Rank2.Retain.Rank
import Rank2.Internal.PeelProof

/-!
# Packing a history cover

The syntax of a row specifies two addresses. A pin or a zero-link row
has just one relevant column, which is listed twice. No determinant
or testing of the weights is needed for the packed graph.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Chase.Paid
open History
variable {m n : ℕ} {u : Cover m} {σ : Equiv.Perm (Line m)}

def encode (m : ℕ) : Line m ≃ Fin (2*m) :=
  finProdFinEquiv.trans (Fin.castOrderIso (Nat.mul_comm m 2)).toEquiv

def lft (u : Cover m) (r : Line m) := match u.recs r with
  | none => r
  | some o => o.ends.l

def rgt (u : Cover m) (r : Line m) := match u.recs r with
  | none => r
  | some o => if o.ends.link then o.ends.r else o.ends.l

def graph (u : Cover m) : Peel.Graph (2*m) where
  left r := encode m (lft u ((encode m).symm r))
  right r := encode m (rgt u ((encode m).symm r))

@[simp] theorem graph_left (u : Cover m) (r : Line m) :
    (graph u).left (encode m r) = encode m (lft u r) := by simp [graph]

@[simp] theorem graph_right (u : Cover m) (r : Line m) :
    (graph u).right (encode m r) = encode m (rgt u r) := by simp [graph]

theorem graph_iff (u : Cover m) (i r : Line m) :
    (graph u).Inc (encode m i) (encode m r) ↔ match u.recs r with
      | none => i = r
      | some o => i = o.ends.l ∨ i = o.ends.r ∧ o.ends.link = true := by
  simp only [Peel.Graph.Inc,graph_left,graph_right,Equiv.apply_eq_iff_eq,lft,rgt]
  cases hr : u.recs r with
  | none => simp [eq_comm]
  | some o => cases ht : o.ends.link <;> simp [ht,eq_comm]

theorem possible (h : ∀ i : Line m, match u.recs (σ i) with
      | none => i = σ i
      | some o => i = o.ends.l ∨ i = o.ends.r ∧ o.ends.link = true) :
    (graph u).Possible := by
  let π := (encode m).symm.trans (σ.trans (encode m))
  refine ⟨π,π.bijective,fun j => ?_⟩
  obtain ⟨i,rfl⟩ := (encode m).surjective j
  simpa only [π,Equiv.trans_apply,Equiv.symm_apply_apply] using
    (graph_iff u i (σ i)).mpr (h i)

def seed (e : Fin n) : Fin n := ⟨0,Nat.zero_lt_of_lt e.isLt⟩

def assignment (G : Peel.Graph n) : Peel.Map n :=
  if hn : 0 < n then Peel.answer G ⟨0,hn⟩ else id

theorem assignment_eq (G : Peel.Graph n) (e : Fin n) :
    assignment G = Peel.answer G (seed e) := by rw [assignment,dite_eq_left (Nat.zero_lt_of_lt e.isLt)]; rfl

theorem matched {G : Peel.Graph n} (hg : G.Possible) : G.Match (assignment G) := by
  by_cases hn : 0 < n
  · rw [assignment,dite_eq_left hn]
    exact Peel.answer_ok hg _
  rw [assignment,dite_eq_right hn]
  exact ⟨Function.bijective_id,fun i => (hn (Nat.zero_lt_of_lt i.isLt)).elim⟩

/-- The permutation type is used only to state and prove the specification.
The charged program computes the forward map and never tests bijectivity. -/
def canonical (G : Peel.Graph n) : Equiv.Perm (Fin n) := by
  classical
  exact if h : Function.Bijective (assignment G) then Equiv.ofBijective _ h else 1

theorem canonical_apply {G : Peel.Graph n} (hg : G.Possible) (i : Fin n) :
    canonical G i = assignment G i := by rw [canonical,dite_eq_left (matched hg).1];rfl

def allocate (u : Cover m) : Equiv.Perm (Line m) :=
  (encode m).trans ((canonical (graph u)).trans (encode m).symm)

theorem encoded (hg : (graph u).Possible) (i : Line m) :
    encode m (allocate u i) = assignment (graph u) (encode m i) := by
  simp [allocate,canonical_apply hg]

theorem allocated (hg : (graph u).Possible) (i : Line m) :
    match u.recs (allocate u i) with
    | none => i = allocate u i
    | some o => i = o.ends.l ∨ i = o.ends.r ∧ o.ends.link = true := by
  apply (graph_iff u i (allocate u i)).mp
  rw [encoded hg]
  exact (matched hg).2 _

end Rank2.Local.Chase.Paid
