import FastLDMI.Arms.DNS.Outside
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar

variable {V K : Type} [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {i j r x y z : V} {n m a k : ℕ}

/-! # Turning mismatch witnesses into implication edges -/

variable {l xs : List V} {mate : V → V} {adj : V → List V} {T : Seg V}
    {G : Gauge V}
variable [DecidableEq K]

variable {c : K}

def Agrees (B : Matrix V V K) (G : Gauge V) (i j : V) (c : K) :=
  ∀ u, G.accept u → i ∈ u → ∀ y ∈ G.space \ u, B i y = c * B j y

theorem Agrees.subset (v : Agrees B G i j c) (a : G.accept u) (q : i ∈ u) :
    diff B G.space i j c ⊆ u := by
  intro y m
  obtain ⟨s,n⟩ := mem_filter.mp m
  by_contra t
  exact n (v u a q y (mem_sdiff.mpr ⟨s,t⟩))

omit [DecidableEq V] [DecidableEq K] in
theorem force_tasks (p : G.forces j i) (w : G.tasks i l) : ∀ x ∈ [i,j], G.tasks x l := by
  intro x v
  rcases List.mem_cons.mp v with rfl|y
  · exact w
  rw [List.mem_singleton.mp y]
  exact w.relay p

theorem Agrees.bridge (v : Agrees B G i j c)
    (e : G.eligible j) (p : G.forces j i)
    (m : l.toFinset = diff B G.space i j c) (b : l.length ≤ G.cap) :
    Bridge B G [i,j] (some i) (some j) ⟨some j,l⟩ := by
  refine ⟨?_,force_tasks p ?_,?_,Projects.refl _ _ _,b⟩
  · intro x q
    have y : j = x := Option.some.inj q
    exact ⟨by simp [y],y ▸ e⟩
  · intro x y
    have z := List.mem_toFinset.mpr y
    rw [m] at z
    exact ⟨(mem_filter.mp z).1,fun _ a q => v.subset a q z⟩
  refine ⟨c,?_⟩
  intro y q p
  change B i y = c * B j y
  by_contra n
  apply p
  rw [← List.mem_toFinset,m]
  exact mem_filter.mpr ⟨q,n⟩

omit [DecidableEq V] [DecidableEq K] in
theorem Bridge.swap {p q : Option V} {R : Pin V}
    (v : Bridge B G [i,j] p q R) : Bridge B G [j,i] q p R := by
  have h (x : V) : x ∈ [j,i] ↔ x ∈ [i,j] := by simp [or_comm]
  exact ⟨fun x q => ⟨(h x).mpr (v.allowed x q).1,(v.allowed x q).2⟩,
    fun x y => v.tasks x ((h x).mp y),v.right,v.left,v.width⟩

theorem passive_bridge (u : Cached B G.space a adj) (p : i ∈ G.space)
    (v : ∀ t, G.accept t → i ∈ t → ¬ Boundary B G.space t i)
    (h : degree B G.space i ≤ 3*a) (m : G.cap = ceiling a)
    (e : G.eligible j) (q : G.forces j i) :
    Bridge B G [i,j] (some i) (some j) ⟨some j,adj i⟩ := by
  refine ⟨?_,force_tasks q ?_,?_,Projects.refl _ _ _,?_⟩
  · intro x w
    have y : j = x := Option.some.inj w
    exact ⟨by simp [y],y ▸ e⟩
  · intro x w
    obtain ⟨y,z⟩ := u.mem p w
    refine ⟨y,fun t a b => ?_⟩
    by_contra n
    exact v t a b ⟨_,mem_sdiff.mpr ⟨y,n⟩,z⟩
  · refine ⟨0,?_⟩
    intro x y w
    rw [zero_mul]
    by_contra z
    exact w ((u.exact p h).mpr ⟨y,z⟩)
  have v := (u i p).short
  simp only [m,ceiling];omega

theorem diff_bound (B : Matrix V V K) (s : Finset V) (i j : V) (c : K) :
    (diff B s i j c).card ≤ degree B s i + degree B s j := by
  have m : diff B s i j c ⊆ neighbors B s i ∪ neighbors B s j := by
    intro x p
    obtain ⟨q,r⟩ := mem_filter.mp p
    by_cases y : B i x ≠ 0
    · exact mem_union_left _ (mem_neighbors.mpr ⟨q,y⟩)
    have z : B i x = 0 := not_not.mp y
    exact mem_union_right _ (mem_neighbors.mpr ⟨q,fun h => r (by rw [z,h,mul_zero])⟩)
  exact (card_le_card m).trans (card_union_le _ _)

end FastLDMI.Arms.DNS
