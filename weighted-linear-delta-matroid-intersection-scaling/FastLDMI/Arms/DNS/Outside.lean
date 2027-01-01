import FastLDMI.Arms.DNS.Gather
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar

variable {V K : Type} [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {i j r x y z : V} {n m a k : ℕ}

/-! # Rank-one exterior profiles and initial pending lists -/

variable {l xs : List V} {mate : V → V} {adj : V → List V} {T : Seg V}
    {G : Gauge V}
variable [DecidableEq K]


def Boundary (B : Matrix V V K) (s u : Finset V) (i : V) :=
  ∃ x ∈ s \ u, B i x ≠ 0

omit [DecidableEq K] in
theorem sameOutside {f g : V → K} (w : Cross B u (s \ u) f g)
    (p : i ∈ u) (q : j ∈ u) (z : Boundary B s u j) :
    ∃ c, ∀ y ∈ s \ u, B i y = c * B j y := by
  obtain ⟨x,a,b⟩ := z
  have m : f j ≠ 0 := by
    intro r;apply b;rw [w.entries j q x a,r,zero_mul]
  refine ⟨f i/f j,fun y d => ?_⟩
  rw [w.entries i p y d,w.entries j q y d,← mul_assoc,div_mul_cancel₀ _ m]

omit [DecidableEq K] in
theorem shared {f g : V → K} (w : Cross B u (s \ u) f g) (p : i ∈ u) (q : j ∈ u)
    (z : Boundary B s u j) (a : x ∈ s \ u) (b : B i x ≠ 0) : B j x ≠ 0 := by
  obtain ⟨c,r⟩ := sameOutside w p q z
  exact fun h => b (by rw [r _ a,h,mul_zero])

theorem outside_of_degree (d : a < degree B s i) (p : u.card ≤ a) : Boundary B s u i := by
  by_contra e
  have y : neighbors B s i ⊆ u := by
    intro j z
    by_contra n
    obtain ⟨m,h⟩ := mem_neighbors.mp z
    exact e ⟨j,mem_sdiff.mpr ⟨m,n⟩,h⟩
  exact (not_le.mpr d) ((card_le_card y).trans p)

theorem high_iff (w : Side h B s u) (m : u.card ≤ a)
    (p : i ∈ u) (q : j ∈ u) (z : 3*a < degree B s j) :
    Boundary B s u i ↔ 2*a < degree B s i := by
  refine ⟨?_,fun e => outside_of_degree (by omega : a < degree B s i) m⟩
  intro d
  obtain ⟨f,g,w⟩ := w.split
  have p : neighbors B s j ⊆ u ∪ neighbors B s i := by
    intro x h
    by_cases r : x ∈ u
    · exact mem_union_left _ r
    obtain ⟨k,y⟩ := mem_neighbors.mp h
    exact mem_union_right _ (mem_neighbors.mpr
      ⟨k,shared w q p d (mem_sdiff.mpr ⟨k,r⟩) y⟩)
  have c := (card_le_card p).trans (card_union_le _ _)
  unfold degree at *
  omega

def opening (mate : V → V) (adj : V → List V) (i : V) (on : Bool) : Pin V :=
  if on then ⟨some i,[mate i]⟩ else ⟨none,mate i :: adj i⟩

theorem open_block (f : Partners h G.space mate) (w : Whole h G.space)
    (z : Cached B G.space a adj) (p : i ∈ G.space) (on : Bool)
    (c : G.cap = ceiling a) (v : ∀ u, G.accept u → Whole h u)
    (e : on = true → G.eligible i)
    (b : on = false → degree B G.space i ≤ 3*a)
    (u : on = false → ∀ t, G.accept t → i ∈ t → ¬ Boundary B G.space t i) :
    Block h B G [i] (opening mate adj i on) := by
  have t : G.together [i] := by
    intro x a y b
    rw [List.mem_singleton.mp a,List.mem_singleton.mp b]
    exact .refl _ _
  have m : G.tasks i [mate i] := by
    intro x j
    rw [List.mem_singleton.mp j]
    exact ⟨f.mem w p,fun t y a => v t y _ a _ (f.link _ p)⟩
  cases on with
  | true =>
    refine ⟨t,?_,?_,?_,?_,?_⟩
    · intro x a
      have r : i = x := Option.some.inj a
      subst x
      exact ⟨List.mem_singleton_self _, e rfl⟩
    · intro x y;rw [List.mem_singleton.mp y];exact m
    · intro x y j a
      rw [List.mem_singleton.mp y] at a
      simpa [opening] using f.two p a
    · intro x y;rw [List.mem_singleton.mp y];exact Projects.refl _ _ _
    simp [opening,c,ceiling];omega
  | false =>
    refine ⟨t,?_,?_,?_,?_,?_⟩
    · intro x a;contradiction
    · intro x y j a
      rw [List.mem_singleton.mp y]
      rcases List.mem_cons.mp a with rfl|d
      · exact m _ List.mem_cons_self
      obtain ⟨r,q⟩ := z.mem p d
      refine ⟨r,?_⟩
      intro t g k
      by_contra l
      exact u rfl t g k ⟨_,mem_sdiff.mpr ⟨r,l⟩,q⟩
    · intro x y j a
      rw [List.mem_singleton.mp y] at a
      have h := f.two p a
      simp only [opening,Bool.false_eq_true,if_false,List.mem_append,List.mem_cons]
      tauto
    · intro x y
      rw [List.mem_singleton.mp y]
      refine ⟨0,?_⟩
      intro j q d
      rw [zero_mul]
      by_contra h
      have v := (z.exact p (b rfl)).mpr ⟨q,h⟩
      exact d (by simp [opening,v])
    have y := (z i p).short
    simp [opening,c,ceiling];omega

end FastLDMI.Arms.DNS
