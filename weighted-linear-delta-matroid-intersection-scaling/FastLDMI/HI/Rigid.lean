import LDMI.Cleave
import LDMI.Support

/-!
# Gluing rigid odd pieces

A single allowed crossing between two odd shores forces the endpoints
of that crossing. The other edges on either shore are immaterial as long
as deleting the crossing endpoint leaves a unique perfect matching.
-/
namespace FastLDMI.HI
open LDMI Finset

variable {U K : Type} [Field K] {A B : Mat U K}
    {s t : Finset U} {x y : U}

def Unique (A : Mat U K) (s : Finset U) := ∃ m, Rigid (Edge A) s m

namespace Unique

theorem empty (A : Mat U K) : Unique A ∅ := ⟨id,Match.empty _ _,by simp⟩

theorem congr (h : Unique A s) (e : ∀ i ∈ s, ∀ j ∈ s, A i j = B i j) :
    Unique B s := by
  obtain ⟨m,hm,uniq⟩ := h
  exact ⟨m,hm.mono (fun i hi j hj => by rw [Edge,Edge,e _ hi _ hj]; exact id),
    fun n hn => uniq _ (hn.mono fun i hi j hj => by rw [Edge,Edge,e _ hi _ hj]; exact id)⟩

variable [DecidableEq U]

theorem regular [Fintype U] (h : Unique A s) (alt : Alt A) : Reg A s := by
  obtain ⟨_,r⟩ := h
  exact r.reg alt

theorem even (h : Unique A s) : s.card % 2 = 0 := by
  obtain ⟨_,r⟩ := h
  exact r.1.toPaired.even

theorem union (a : Unique A s) (b : Unique A t) (d : Disjoint s t)
    (sep : ∀ i ∈ s, ∀ j ∈ t, A i j = 0) : Unique A (s ∪ t) := by
  obtain ⟨_,u⟩ := a
  obtain ⟨_,v⟩ := b
  refine ⟨_,u.join v d ?_⟩
  intro l h
  apply h.toPaired.restrict subset_union_left
  intro i hi
  have good := mem_union_left t hi
  exact (mem_union.mp (h.mem good)).resolve_right fun z => h.edge good (sep i hi _ z)

theorem link (a : Unique A s) (alt : Alt A) (e : Edge A x y)
    (hx : x ∉ s) (hy : y ∉ s)
    (forced : ∀ n, Match (Edge A) (insert x (insert y s)) n → n x = y) :
    Unique A (insert x (insert y s)) := by
  obtain ⟨m,hm,uniq⟩ := a
  have ne := alt.ne e
  refine ⟨_,hm.link hx hy ne e (alt.flip e),?_⟩
  intro n h i hi
  have nx := forced _ h
  have ny : n y = x := by simpa [nx] using h.inv (mem_insert_self x _)
  simp only [mem_insert] at hi
  rcases hi with rfl|rfl|hi
  · simpa using nx
  · simpa [LDMI.link,ne.symm] using ny
  · have sub : s ⊆ insert x (insert y s) := by grind
    have k : Paired n s := by
      refine h.toPaired.restrict sub (fun j hj => ?_)
      have l := h.mem (sub hj)
      have eq := h.inv (sub hj)
      grind
    rw [link_off hx hy hi]
    exact uniq _ (h.restrict sub k) _ hi

theorem leaf (a : Unique A s) (alt : Alt A) (e : Edge A x y)
    (hx : x ∉ s) (hy : y ∉ s) (blank : ∀ j ∈ s, A x j = 0) :
    Unique A (insert x (insert y s)) := by
  refine a.link alt e hx hy ?_
  intro n h
  have mem := mem_insert_self x (insert y s)
  have f := h.mem mem
  have ne := h.ne mem
  have g := h.edge mem
  unfold Edge at g
  grind

theorem pair (alt : Alt A) (e : Edge A x y) :
    Unique A {x,y} := (empty A).leaf alt e (by simp) (by simp) (by simp)

theorem forced (a : Unique A (s.erase x)) (b : Unique A (t.erase y))
    (hx : x ∈ s) (hy : y ∈ t) (d : Disjoint s t) (alt : Alt A) (e : Edge A x y)
    (one : ∀ i ∈ s, ∀ j ∈ t, Edge A i j → i = x ∧ j = y) :
    Unique A (s ∪ t) := by
  have old := a.union b (d.mono (erase_subset _ _) (erase_subset _ _))
    (fun i hi j hj => by
      by_contra p
      exact (mem_erase.mp hi).1 (one _ (mem_erase.mp hi).2 _ (mem_erase.mp hj).2 p).1)
  let w := s.erase x ∪ t.erase y
  have eq : insert x (insert y w) = s ∪ t := by unfold w; grind
  rw [← eq]
  refine old.link alt e (by grind) (by grind) ?_
  intro n h
  rw [eq] at h
  by_contra bad
  have z : Paired n s := by
    refine h.toPaired.restrict subset_union_left (fun i hi => ?_)
    have mem := mem_union_left t hi
    apply (mem_union.mp (h.mem mem)).resolve_right
    intro q
    obtain ⟨rfl,u⟩ := one i hi _ q (h.edge mem)
    exact bad u
  have := z.even
  have := a.even
  have := card_erase_add_one hx
  omega

theorem prepend (left : Unique A (s.erase x)) (right : Unique A t)
    (hx : x ∈ s) (hy : y ∉ s) (yt : y ∉ t) (d : Disjoint s t)
    (alt : Alt A) (e : Edge A x y)
    (one : ∀ i ∈ s, Edge A i y → i = x)
    (none : ∀ i ∈ s, ∀ j ∈ t, A i j = 0) :
    Unique A (s ∪ insert y t) := by
  refine left.forced (by simpa [yt] using right) hx (mem_insert_self y t) (by grind) alt e ?_
  intro i hi j hj edge
  rcases mem_insert.mp hj with rfl|hj
  · exact ⟨one i hi edge,rfl⟩
  · exact (edge (none i hi j hj)).elim

end Unique
end FastLDMI.HI
