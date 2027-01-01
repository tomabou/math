import FastLDMI.Arms.TF.Render

/-! # Ordering and decoding an ordered sequence of virtual choices -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.TF
open Dag Polar

variable {I V K : Type} [Fintype I] [LinearOrder I] [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {f g x y r : V → K} {A : Site V K}
    {s t u q : Finset V} {P L R : List (Band I V K)} {X Y : Band I V K}
    {D E : List (Slot V K)} {v : I → V → K} {d : I → Finset V}
    {a b w : Finset I} {i j : I} {C : Board I K}

section
omit [Fintype I] [Fintype V] [DecidableEq V] [Field K]

theorem cycle (x : Beats a b) (y : Beats b w) (z : Beats w a) : a = b ∧ b = w := by
  suffices u : b \ a ∪ w \ b ∪ a \ w = ∅ by
    simp only [union_eq_empty,sdiff_eq_empty_iff_subset] at u
    exact ⟨(x.eq (u.2.trans u.1.2)),y.eq (u.1.1.trans u.2)⟩
  by_contra m
  obtain ⟨i,v,g⟩ := Finset.exists_max_image _ id (nonempty_iff_ne_empty.mpr m)
  simp only [mem_union,mem_sdiff,id] at v g
  rcases v with ((⟨n,h⟩|⟨n,h⟩)|⟨n,h⟩)
  · obtain ⟨j,o,p,q⟩ := x _ n h
    exact q.not_ge (g j (by tauto))
  · obtain ⟨j,o,p,q⟩ := y _ n h
    exact q.not_ge (g j (by tauto))
  obtain ⟨j,o,p,q⟩ := z _ n h
  exact q.not_ge (g j (by tauto))

theorem against (x : Beats a b) (y : Beats b a) : a = b :=
  (cycle x y (.refl _)).1

theorem lift (m : i ∈ X.via) (n : j ∈ X.via) (h : i ≤ j)
    (p : Aligned (X :: P)) (r : Available a P) (s : Available b P)
    (y : Beats b a) : Beats (insert j b) (insert i a) ∧
    (insert i a = insert j b → i = j ∧ a = b) := by
  have k : Beats ({j} : Finset I) {i} := by
    intro l u v
    simp only [mem_singleton] at u v
    subst l
    exact ⟨j,mem_singleton_self _,by simpa using Ne.symm v,lt_of_le_of_ne h v⟩
  have t := k.union y (disjoint_singleton_left.mpr (r.out p n))
    (disjoint_singleton_right.mpr (s.out p m))
  simp only [singleton_union] at t
  refine ⟨t,fun e => ?_⟩
  have z : i = j := (mem_insert.mp (e ▸ (mem_insert_self i a) : i ∈ insert j b)).resolve_right
    (s.out p m)
  subst j
  have k := congrArg (fun v : Finset I => v.erase i) e
  exact ⟨rfl,by simpa [r.out p m,s.out p m] using k⟩

theorem extra (m : i ∈ X.via) (p : Aligned (X :: P))
    (r : Available a P) (_s : Available b P) (y : Beats b a) :
    Beats (insert i b) a ∧ insert i b ≠ a := by
  have t := (Beats.sub (empty_subset ({i} : Finset I))).union y
    (disjoint_singleton_left.mpr (r.out p m)) (disjoint_empty_right _)
  rw [singleton_union,empty_union] at t
  exact ⟨t,fun e => r.out p m (e ▸ mem_insert_self _ _)⟩

end

def gather (d : I → Finset V) (a : Finset I) := a.biUnion d

omit [Fintype I] [Fintype V] [Field K] in
theorem gather_insert : gather d (insert i a) = d i ∪ gather d a := by
  ext; simp [gather]

omit [Fintype I] in
theorem Available.decoded (l : Available a P) (p : Ready h B v d P)
    (m : March h B s (sites P) t) : gather d a ⊆ s \ t := by
  intro j n
  obtain ⟨i,u,z⟩ := mem_biUnion.mp n
  obtain ⟨X,r,y⟩ := l _ u
  obtain ⟨_,e,w⟩ := m.member (List.mem_map_of_mem r)
  have g := ((p _ r).real _ y).sub z
  exact mem_sdiff.mpr ⟨e g,disjoint_left.mp w g⟩

end FastLDMI.Arms.TF
