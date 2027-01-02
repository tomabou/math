import NR15.Tier.IncidenceOwnership

/-!
The owners of a merged block are the old labels and both endpoints
of every first-cost edge. We split these into disjoint pieces for
counting and for recombining outer products.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Incidence
open Finset
variable {C E I : Type} [DecidableEq I]

def bits (x : Finset I) (i : I) := decide (i ∈ x)

theorem bits_inj : Function.Injective (bits (I := I)) := by
  intro a b h
  ext i
  simpa [bits] using congrFun h i

def rows (col : Finset I → Bool) (s : Finset (Finset I)) :=
  s.filter (fun x => col x = false)

def used (col : Finset I → Bool) (s : Finset (Finset I)) (d : Finset I) :=
  d ∩ (rows col s).biUnion id

theorem mem_used {col : Finset I → Bool} {s : Finset (Finset I)} {d : Finset I} {i : I} :
    i ∈ used col s d ↔ i ∈ d ∧ ∃ x ∈ s, col x = false ∧ i ∈ x := by
  simp [used,rows,and_assoc]

structure Bound (col : Finset I → Bool) (d : Finset I) (s : Finset (Finset I)) : Prop where
  positive : 0 < (rows col s).card
  pay : 2 * (used col s d).card ≤ 3 * ((rows col s).card - 1)
  single : ∀ x ∈ s, ((x ∩ d) \ used col s d).card ≤ 1

variable [Fintype C] [Fintype E] [DecidableEq C] [DecidableEq E]
structure Merge (C E I : Type) [Fintype C] [Fintype E]
    [DecidableEq C] [DecidableEq E] [DecidableEq I] where
  col : Finset I → Bool
  block : C → Finset I
  labels : C → Finset (Finset I)
  part : C → Finset E
  edge : E → Bool → Finset I
  owner : C → E → Bool
  side : ∀ e a, col (edge e a) = a
  inside : ∀ c, ∀ e ∈ part c, edge e (owner c e) ∈ labels c
  agree : ∀ c, ∀ x ∈ labels c, ∀ y ∈ labels c, ∀ i, i ∉ block c → (i ∈ x ↔ i ∈ y)
  sep : ∀ c d, c ≠ d → Disjoint (block c) (block d)
  unique : ∀ e f a b, edge e a = edge f b → e = f
  total : ∀ e f i, (bits (edge e false) i).toNat + (bits (edge e true) i).toNat =
    (bits (edge f false) i).toNat + (bits (edge f true) i).toNat
  live : ∀ c, 2 ≤ (part c).card
  many : ∀ e, 2 ≤ (incident part e).card

namespace Merge
variable (m : Merge C E I)

def geometry : Geometry m.part I where
  block := fun c => m.block c
  sep c d n := Finset.disjoint_coe.mpr (m.sep c d n)
  pat e a := bits (m.edge e a)
  owner := m.owner
  uniq e f a b eq := m.unique _ _ _ _ (bits_inj eq)
  total := m.total
  agree c e he f hf i n := by
    have t := m.agree c _ (m.inside c e he) _ (m.inside c f hf) i n
    simp [bits,t]
  live := m.live

def root := univ.biUnion m.block
def edgeSet := univ.image (fun p : E × Bool => m.edge p.1 p.2)
def retained (c : C) := m.labels c \ m.edgeSet
def combined := univ.biUnion m.retained ∪ m.edgeSet

theorem mem_edgeSet {x : Finset I} :
    x ∈ m.edgeSet ↔ ∃ e a, x = m.edge e a := by
  simp [edgeSet, eq_comm]

theorem mem_combined {x : Finset I} :
    x ∈ m.combined ↔ (∃ c, x ∈ m.labels c) ∨ (∃ e a, x = m.edge e a) := by
  simp only [combined,retained,mem_union,mem_biUnion,mem_univ,true_and,mem_sdiff,
    m.mem_edgeSet,exists_and_right]
  tauto

theorem contains (c : C) : m.labels c ⊆ m.combined :=
  fun _ h => m.mem_combined.mpr (Or.inl ⟨c,h⟩)

theorem endpoint (e : E) (a : Bool) : m.edge e a ∈ m.combined :=
  m.mem_combined.mpr (Or.inr ⟨e,a,rfl⟩)

theorem fits (c : C) {x : Finset I} (h : x ∈ m.labels c) : m.geometry.Fits c (bits x) := by
  intro e he i hi
  change bits x i = bits (m.edge e (m.owner c e)) i
  simp [bits,m.agree c x h _ (m.inside c e he) i hi]

variable [Nonempty E] [Nonempty C]
theorem cycle : Cycle m.part := m.geometry.cycle m.many

theorem old_endpoint {c : C} {e : E} {a : Bool} (h : m.edge e a ∈ m.labels c) :
    e ∈ m.part c ∧ a = m.owner c e :=
  m.geometry.contact_of_equal m.cycle (m.fits _ h)

theorem separate {c d : C} (n : c ≠ d) : Disjoint (m.retained c) (m.retained d) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨e,he,u⟩ := m.geometry.contact_of_other m.cycle (Ne.symm n)
    (m.fits _ (mem_sdiff.mp hx).1) (m.fits _ (mem_sdiff.mp hy).1)
  exact (mem_sdiff.mp hx).2 (m.mem_edgeSet.mpr ⟨e,m.owner c e,bits_inj u⟩)

theorem outside {i : I} (n : i ∉ m.root) (x : Finset I) (hx : x ∈ m.combined)
    (e : E) (a : Bool) : i ∈ x ↔ i ∈ m.edge e a := by
  have miss (c : C) : i ∉ m.geometry.block c :=
    fun h => n (mem_biUnion.mpr ⟨c,mem_univ _,h⟩)
  have fixed (f : E) (b : Bool) : i ∈ m.edge f b ↔ i ∈ m.edge e a := by
    obtain ⟨z⟩ := ‹Nonempty C›
    have eq : bits (m.edge f b) i = bits (m.edge e a) i :=
      m.geometry.fixed_out m.cycle z miss f e b a
    simpa [bits] using eq
  rcases m.mem_combined.mp hx with ⟨c,hc⟩ | ⟨f,b,rfl⟩
  · obtain ⟨f,hf,_⟩ := m.geometry.get_anchor c false
    exact (m.agree c _ hc _ (m.inside c _ hf) i (miss c)).trans (fixed _ _)
  · exact fixed _ _

theorem merged_agree (x : Finset I) (hx : x ∈ m.combined) (y : Finset I)
    (hy : y ∈ m.combined) (i : I) (n : i ∉ m.root) : i ∈ x ↔ i ∈ y := by
  obtain ⟨e⟩ := ‹Nonempty E›
  exact (m.outside n _ hx e false).trans (m.outside n _ hy e false).symm

end Merge
end NR15.Tier.Incidence
