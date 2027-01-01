import PfaffianRecognition.Sign
import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# Comparison with mathlib's graph-theoretic definition

Every finite labelled simple graph has an encoding of the input type.
The perfect partner permutations are in bijection with the perfect
matchings in mathlib. Neither conversion is used as an algorithmic step.
-/
noncomputable section
set_option autoImplicit false
namespace Pfaffian

variable {n m : ℕ} {G : Graph n m} {σ : Perm n}

def asGraph (h : Simple G) : SimpleGraph (Fin n) where
  Adj i j := ∃ e, Joins G e i j
  symm := fun _ _ ⟨e,a⟩ => ⟨e,a.symm⟩
  loopless := ⟨fun _ ⟨_,a⟩ => a.ne h rfl⟩

theorem all_graphs (H : SimpleGraph (Fin n)) :
    ∃ (m : ℕ) (G : Graph n m) (h : Simple G), asGraph h = H := by
  classical
  let E := {p : Fin n × Fin n // p.1 < p.2 ∧ H.Adj p.1 p.2}
  let r := (Fintype.equivFin E).symm
  let A : Graph n (Fintype.card E) := fun e => (r e).1
  have a : Simple A := ⟨fun e => (r e).property.1,
    fun _ _ t => r.injective (Subtype.ext t)⟩
  refine ⟨_,A,a,?_⟩
  have mem (i j : Fin n) (lt : i < j) (adj : H.Adj i j) : ∃ e, A e = (i,j) := by
    obtain ⟨e,b⟩ := r.surjective ⟨(i,j),lt,adj⟩
    exact ⟨e,congrArg Subtype.val b⟩
  ext i j
  constructor
  · rintro ⟨e,t⟩
    have b : H.Adj (A e).1 (A e).2 := (r e).property.2
    rcases t with t|t
    · simpa [t] using b
    · simpa [t] using b.symm
  · intro adj
    rcases lt_or_gt_of_ne adj.ne with lt|gt
    · obtain ⟨e,b⟩ := mem i j lt adj
      exact ⟨e,Or.inl b⟩
    · obtain ⟨e,b⟩ := mem j i gt adj.symm
      exact ⟨e,Or.inr b⟩

def submatching (h : Simple G) (p : Perfect G σ) : (asGraph h).Subgraph where
  verts := Set.univ
  Adj i j := σ i = j
  adj_sub := by
    rintro i _ rfl
    exact p.2 i
  edge_vert := fun _ => Set.mem_univ _
  symm := by
    rintro i _ rfl
    exact p.twice i

lemma submatching_perfect (h : Simple G) (p : Perfect G σ) :
    (submatching h p).IsPerfectMatching :=
  SimpleGraph.Subgraph.isPerfectMatching_iff.mpr fun i => ⟨σ i,rfl,fun _ a => Eq.symm a⟩

lemma submatching_uses (h : Simple G) (p : Perfect G σ) (e : Fin m) :
    (submatching h p).Adj (G e).1 (G e).2 ↔ Uses G σ e := Iff.rfl

theorem submatching_surjective (h : Simple G) (M : (asGraph h).Subgraph)
    (q : M.IsPerfectMatching) : ∃ σ, ∃ p : Perfect G σ, submatching h p = M := by
  have w := SimpleGraph.Subgraph.isPerfectMatching_iff.mp q
  choose a b using fun i => (w i).exists
  have inv : Function.Involutive a := fun i => q.1.eq_of_adj_left (b (a i)) (b i).symm
  let σ := inv.toPerm a
  have p : Perfect G σ := ⟨rfl,fun i => M.adj_sub (b i)⟩
  refine ⟨σ,p,SimpleGraph.Subgraph.ext ?_ ?_⟩
  · exact (Set.eq_univ_of_forall fun i => M.edge_vert (b i)).symm
  · funext i j
    change (a i = j) = M.Adj i j
    exact propext ⟨fun eq => eq ▸ b i,q.1.eq_of_adj_left (b i)⟩

/-- No perfect matchings are omitted or counted more than once. -/
def matchingEquiv (h : Simple G) :
    {σ // Perfect G σ} ≃ {M : (asGraph h).Subgraph // M.IsPerfectMatching} := by
  let f : {σ // Perfect G σ} → {M : (asGraph h).Subgraph // M.IsPerfectMatching} :=
    fun s => ⟨submatching h s.2,submatching_perfect h s.2⟩
  apply Equiv.ofBijective f
  constructor
  · intro s t eq
    apply Subtype.ext
    apply Equiv.ext
    intro i
    have a : (f s).val.Adj i (t.val i) := by rw [eq]; exact Eq.refl _
    exact a
  · rintro ⟨M,q⟩
    obtain ⟨σ,p,t⟩ := submatching_surjective h M q
    exact ⟨⟨σ,p⟩,Subtype.ext t⟩

end Pfaffian
