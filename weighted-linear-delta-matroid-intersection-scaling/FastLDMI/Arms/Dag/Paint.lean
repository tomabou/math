import FastLDMI.Arms.Dag.Pivot

/-! # A partition into classes, with the first position as representative -/
open Finset
namespace FastLDMI.Arms.Dag
open Col

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {M : I → Col I K} {x y z u v p : Col I K} {s t w A L J : Finset I} {i j : I}
    {φ : I → I}

def color (A : Finset I) (φ : I → I) (i : I) := A.filter (fun j => φ j = i)

def roots (A : Finset I) (φ : I → I) := A.filter (fun i => φ i = i)

def LowAt (L : Finset I) (x : Col I K) (i : I) := ∀ j ∈ L, x.r j ≠ 0 → j < i

def Closed (A : Finset I) (φ : I → I) (s : Finset I) :=
  ∀ i ∈ A, φ i ∈ s ↔ i ∈ s

structure Paint (M : I → Col I K) (A L : Finset I) (φ : I → I) : Prop
    extends Base M A L where
  fixed : ∀ i ∈ A, φ i ∈ roots A φ
  earlier : ∀ i ∈ A, φ i ≤ i
  entry : ∀ i ∈ A, Ratio (L \ color A φ (φ i)) (M (φ i)) (M i)

structure Hold (M : I → Col I K) (A L : Finset I) (φ : I → I)
    (s : Finset I) (i : I) (x : Col I K) : Prop extends Clan M A L s x where
  closed : Closed A φ s
  ge : ∀ j ∈ s, i ≤ j
  low : LowAt L x i
  orig : s.Nonempty → x = M i ∧ i ∈ s

structure Root (M : I → Col I K) (A L : Finset I) (φ : I → I)
    (s : Finset I) (i : I) : Prop extends Hold M A L φ s i (M i) where
  mem : i ∈ s

section
omit [Fintype I]

@[simp] theorem mem_color : j ∈ color A φ i ↔ j ∈ A ∧ φ j = i := mem_filter

@[simp] theorem mem_roots : j ∈ roots A φ ↔ j ∈ A ∧ φ j = j := mem_filter

theorem Closed.union (a : Closed A φ s) (b : Closed A φ t) :
    Closed A φ (s ∪ t) := fun i n => by rw [mem_union,mem_union,a i n,b i n]

theorem Base.initial (b : Base M A L) : Paint M A L id :=
  ⟨b,fun _ m => mem_roots.mpr ⟨m,rfl⟩,fun _ _ => le_rfl,fun _ _ => Ratio.refl _ _⟩

theorem Base.trim (b : Base M A L) (sub : J ⊆ L) (n : A ⊆ J) : Base M A J :=
  ⟨b.upper,n,b.active,fun _ l => b.special _ (sub l)⟩

theorem Paint.trim (b : Paint M A L φ) (sub : J ⊆ L) (n : A ⊆ J) : Paint M A J φ :=
  ⟨b.toBase.trim sub n,b.fixed,b.earlier,
    fun i k => (b.entry i k).sub (sdiff_subset_sdiff sub Subset.rfl)⟩

theorem Hold.trim (a : Hold M A L φ s i x) (sub : J ⊆ L) : Hold M A J φ s i x :=
  ⟨⟨a.subset,a.ord,fun i k => (a.ratio i k).sub (sdiff_subset_sdiff sub Subset.rfl),
    a.reach,a.off⟩,a.closed,a.ge,fun j m => a.low j (sub m),a.orig⟩

theorem Root.trim (a : Root M A L φ s i) (sub : J ⊆ L) : Root M A J φ s i :=
  ⟨a.toHold.trim sub,a.mem⟩

theorem Paint.root (b : Paint M A L φ) (n : i ∈ roots A φ) :
    Root M A L φ (color A φ i) i := by
  obtain ⟨a,f⟩ := mem_roots.mp n
  have h : i ∈ color A φ i := mem_color.mpr ⟨a,f⟩
  have v : color A φ i ⊆ A := fun _ t => (mem_color.mp t).1
  have y (j) (k : j ∈ color A φ i) : i ≤ j :=
    (mem_color.mp k).2 ▸ b.earlier j (v k)
  refine ⟨⟨⟨v,fun _ t => b.active _ (v t),?_,b.active i a,
    fun j k => b.upper i j (y j k)⟩,?_,y,fun _ _ => b.upper.low _ _,fun _ => ⟨rfl,h⟩⟩,h⟩
  · intro j m
    have d := b.entry j (v m)
    rwa [(mem_color.mp m).2] at d
  intro j m
  obtain ⟨l,r⟩ := mem_roots.mp (b.fixed j m)
  simp [l,r,m]

theorem Hold.owner (a : Hold M A L φ s i x) (k : j ∈ s) : i ≤ φ j :=
  a.ge _ ((a.closed j (a.subset k)).mpr k)

theorem Root.is_root (b : Paint M A L φ) (a : Root M A L φ s i) :
    i ∈ roots A φ :=
  mem_roots.mpr ⟨a.subset a.mem,le_antisymm
    (b.earlier _ (a.subset a.mem)) (a.owner a.mem)⟩

theorem Hold.away (a : Hold M A L φ s i x) (m : j ∈ A) (n : j ∉ s) :
    Disjoint s (color A φ (φ j)) := by
  refine disjoint_left.mpr fun k v w => ?_
  have q := (a.closed k (a.subset v)).mpr v
  rw [(mem_color.mp w).2] at q
  exact n ((a.closed j m).mp q)

end
end FastLDMI.Arms.Dag
