import FastLDMI.Shoal.Rise

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Shoal
open Arms Polar Port Gale Coast Star
open Arms.Portal
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q : V → V} {B : Matrix V V K} {s t u d H : Finset V}
    {f g x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R N : List (Site V K)} {p : V}

variable {l r : List V} {D E : List (Slot V K)}

open TF
variable {m : V → V} {n : ℕ} {F : Book V K n} {j₀ : Fin n → V}


/-- All tests using the large star suffice to exclude the side-only
terminals as well. This is a polynomial identity argument only. -/
theorem close (z : Plan h q B A p H l r P t)
    (u : Coast.Later h B A g H) : Coast.Later h B A g (H ∪ t) := by
  let Q := (start A.normal g).process q B P
  have e := z.route.lane
  have a (i) (k : i ∈ H) (b : i ≠ p) (s) (m : Packet q t s) :
      Q.det (unitVec K p) (echo B s (B i)) = 0 := by
    have w : Coast.Real h t s := ⟨m.sub,(z.tail.other.sub m.sub).shape.mpr m.whole,m.nonempty⟩
    exact u.cut z.calm e (z.tail.append k b m.sub w.legal) (z.tail.wedge k b w)
      (not_disjoint_iff.mpr ⟨p,by simp,z.tail.pivot⟩)
  have b (x : V → K) (n : Supp t x) : Q.det x (unitVec K p) = 0 := by
    rw [Q.skew]
    suffices y : Q.right (unitVec K p) x = 0 by exact neg_eq_zero.mpr y
    by_contra d
    obtain ⟨f,w⟩ := Module.Projective.exists_dual_ne_zero K d
    obtain ⟨r,m⟩ := probe_exists (f.comp (Q.right (unitVec K p)))
    have k : ∀ i ∈ t, r i = 0 := by
      apply z.tail.full
      intro i u y
      rintro ⟨s,v,l,j⟩
      have t₀ : Packet q t s := ⟨v,l,nonempty_of_test j⟩
      apply ((t₀.broken z.tail.clean).signal _ _).mp j
      rw [← m,LinearMap.comp_apply,show Q.right _ _ = 0 from a _ u y _ t₀,map_zero]
    apply w
    rw [show f _ = _ from m x,dotProduct_comm,support_dot n (w := 0) k,dotProduct_zero]
  intro s m n o
  have w : Disjoint s H := by_contra (fun d => u s m d o)
  obtain ⟨y,_⟩ := pull e z.calm m n
  have k : s ∩ (H ∪ t) ⊆ t := fun i d => (mem_union.mp (mem_inter.mp d).2).resolve_left
    (disjoint_left.mp w (mem_inter.mp d).1)
  obtain ⟨x,y',v⟩ := (y.broken z.tail.calm).twin
  exact (e.connect z.calm A.normal g y v).mp
    ⟨s \ (H ∪ t),sdiff_subset_sdiff m.sub Subset.rfl,by
      have g := m.legal.meet z.calm.fix (z.calm.whole.diff z.tail.calm.whole)
      rw [← inter_sdiff_assoc,inter_eq_left.mpr m.sub] at g
      exact (e.mirror.sub (sdiff_subset_sdiff m.sub Subset.rfl)).shape.mp g,
      by rwa [sdiff_union_inter]⟩
    (Q.parallel x y' (unitVec K p) (b _ (v.left.mono k)) (b _ (v.right.mono k)) (port z g))


end
end FastLDMI.Shoal
