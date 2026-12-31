import Rank2.Forest.ExposureTrail
import Rank2.Internal.Dfs

/-! Dynamic construction of branch metadata. This is the combinatorial
part of a directed spanning-forest sweep used to implement the dense
graph choices in the exposure argument. Every state will be represented
by two Boolean masks and an array of parent pointers. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Audit.Grow
open Expose.Play Internal.Cut
open scoped Classical

abbrev Relation (m : ℕ) := Fin m → Fin m → Prop
abbrev Parent (m : ℕ) := Fin m → Fin m

variable {m : ℕ} {E F : Relation m} {A X V D : Set (Fin m)}
  {p : Parent m} {x y u v r : Fin m}

/-- Self pointers represent roots or vertices outside the region. -/
def arcs (p : Parent m) : Finset (PairAt m) :=
  (Finset.univ.filter fun i => p i ≠ i).image fun i => (p i,i)

theorem arc_iff (p : Parent m) (u v : Fin m) :
    Graph (arcs p) u v ↔ p v = u ∧ p v ≠ v := by
  simp [Graph,arcs,Prod.ext_iff,and_comm]

theorem arcs_size (p : Parent m) : (arcs p).card ≤ m :=
  Finset.card_image_le.trans ((Finset.card_filter_le ..).trans (by simp))

structure Forest (E : Relation m) (A X : Set (Fin m)) (p : Parent m) : Prop where
  roots : A ⊆ X
  off : ∀ j ∉ X, p j = j
  fixed : ∀ j ∈ A, p j = j
  up : ∀ j ∈ X, p j ∈ X
  valid : ∀ j, p j ≠ j → E (p j) j
  reaches : Reaches X A (Graph (arcs p))

theorem Forest.source (f : Forest E A X p) : Forest (Graph (arcs p)) A X p :=
  ⟨f.roots,f.off,f.fixed,f.up,fun _ hj => (arc_iff ..).mpr ⟨rfl,hj⟩,f.reaches⟩

theorem Forest.arrow (f : Forest E A X p) (h : Graph (arcs p) u v) :
    u ∈ X ∧ v ∈ X ∧ E u v := by
  obtain ⟨rfl,hv⟩ := (arc_iff ..).mp h
  have hx : v ∈ X := by_contra fun ho => hv (f.off v ho)
  exact ⟨f.up v hx,hx,f.valid v hv⟩

theorem Forest.start (E : Relation m) (A : Set (Fin m)) : Forest E A A id :=
  ⟨Set.Subset.rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ h => h,fun _ h => (h rfl).elim,
    fun _ hs ht h => (h (Set.Subset.antisymm hs ht)).elim⟩

def visits (E : Relation m) (V X : Set (Fin m)) (x : Fin m) :=
  {y | y ∈ V ∧ y ∉ X ∧ E x y}

def write (p : Parent m) (x : Fin m) (U : Set (Fin m)) : Parent m :=
  fun j => if j ∈ U then x else p j

theorem Forest.expand (f : Forest E A X p) (hx : x ∈ X)
    {U : Set (Fin m)} (hout : ∀ j ∈ U, j ∉ X) (hadj : ∀ j ∈ U, E x j) :
    Forest E A (X ∪ U) (write p x U) := by
  refine ⟨f.roots.trans Set.subset_union_left,?_,?_,?_,?_,?_⟩
  · intro j hj
    rw [write,ite_eq_right (fun h => hj (.inr h)),f.off _ (fun h => hj (.inl h))]
  · intro j hj
    rw [write,ite_eq_right (fun h => hout j h (f.roots hj)),f.fixed _ hj]
  · intro j hj
    unfold write
    split
    · exact .inl hx
    · next hu => exact .inl (f.up j (hj.resolve_right hu))
  · intro j hj
    unfold write at hj ⊢
    by_cases he : j ∈ U
    · rw [ite_eq_left he]
      exact hadj _ he
    · rw [ite_eq_right he] at hj ⊢
      exact f.valid _ hj
  intro T hs ht hne
  by_cases hc : X ⊆ T
  · have hm : ¬ U ⊆ T := fun hu => hne (Set.Subset.antisymm hs (Set.union_subset hc hu))
    obtain ⟨j,hj,hn⟩ := Set.not_subset.mp hm
    refine ⟨x,hc hx,j,⟨.inr hj,hn⟩,(arc_iff ..).mpr ?_⟩
    rw [write,ite_eq_left hj]
    exact ⟨rfl,fun h => hn (h ▸ hc hx)⟩
  have he : T ∩ X ≠ X := fun g => hc fun j h => (show j ∈ T ∩ X by rwa [g]).1
  obtain ⟨u,hu,v,hv,h⟩ := f.reaches (T ∩ X) Set.inter_subset_right
    (fun _ h => ⟨ht h,f.roots h⟩) he
  refine ⟨u,hu.1,v,⟨.inl hv.1,fun h => hv.2 ⟨h,hv.1⟩⟩,(arc_iff ..).mpr ?_⟩
  rw [write,ite_eq_right (fun h => hout v h hv.1)]
  exact (arc_iff ..).mp h

structure Sweep (E : Relation m) (V A X D : Set (Fin m)) (p : Parent m) : Prop
    extends Forest E A X p where
  domain : X ⊆ V
  seen : D ⊆ X
  closed : ∀ i ∈ D, ∀ j ∈ V, E i j → j ∈ X

theorem Sweep.start (E : Relation m) (ha : A ⊆ V) : Sweep E V A A ∅ id :=
  ⟨Forest.start ..,ha,Set.empty_subset _,fun _ h => h.elim⟩

theorem Sweep.next (s : Sweep E V A X D p) (hx : x ∈ X \ D) :
    Sweep E V A (X ∪ visits E V X x) (insert x D) (write p x (visits E V X x)) := by
  refine ⟨s.toForest.expand hx.1 (fun _ h => h.2.1) (fun _ h => h.2.2),
    Set.union_subset s.domain (fun _ h => h.1),
    Set.insert_subset (.inl hx.1) (s.seen.trans Set.subset_union_left),?_⟩
  rintro i (rfl|hi) j hj he
  · by_cases hg : j ∈ X
    · exact .inl hg
    · exact .inr ⟨hj,hg,he⟩
  exact .inl (s.closed i hi j hj he)

theorem Sweep.stop (s : Sweep E V A X D p) (h : Reaches V A E) (he : X \ D = ∅) :
    X = V := by
  by_contra hn
  obtain ⟨i,hi,j,hj,hij⟩ := h X s.domain s.roots hn
  have hD : i ∈ D := by_contra fun hd => by
    have hm : i ∈ X \ D := ⟨hi,hd⟩
    rw [he] at hm; exact hm
  exact hj.2 (s.closed i hD j hj.1 hij)

end Rank2.Audit.Grow
