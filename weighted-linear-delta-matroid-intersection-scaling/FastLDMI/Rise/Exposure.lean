import FastLDMI.Rise.Leading

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Rise
open Polar
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {h i j k : V}
  {P R : Rep V K} {A : Matrix V V K} {x y : H V → K} {f r : V → K} {q : V → ℤ}
  {J : Finset V} {T S : Table V K} {b : ℤ}

/-- A physical support witnessing an arbitrarily prescribed second
reader. Its price depends only on the cheapest nonzero layer. -/
theorem exposure (a : T.Good h) (g : f h = 0) (d : f j ≠ 0) :
    ∃ J, T.legal J ∧ T.fee J ≤ T.q j + T.q h ∧ Tests (T.state J) h f := by
  classical
  let e := univ.filter fun i => f i ≠ 0
  have y : e.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,d⟩⟩
  obtain ⟨k,w,r⟩ := exists_min_image e T.q y
  have m (i : V) (n : f i ≠ 0) : T.q k ≤ T.q i := r i (mem_filter.mpr ⟨mem_univ _,n⟩)
  have l : tier T.q (T.q k) f ≠ 0 := by
    intro z
    apply (mem_filter.mp w).2
    simpa [tier] using congrFun z k
  obtain ⟨R,⟨J,b,u⟩,v⟩ := a.full.tests _ l
  have p := a.plane J
  obtain ⟨i,ni,s⟩ := show_position u.plane (Layer.even u (a.even b)) v
  obtain ⟨x,o⟩ := tier_ne ni
  have ne : i ≠ h := fun y => o (y ▸ g)
  obtain ⟨c,t⟩ := (Layer.test u _).mp s
  refine ⟨J,b,?_,?_⟩
  · rw [score_eq,Table.cap,pattern_bill ne] at t
    have := m j d
    omega
  rw [← x] at v
  have z : Peak (T.state J) T.q (pattern i h) := ⟨c,by rw [t]; exact a.bound _ b⟩
  rw [Layer.read u p (single_pattern i h) c t] at v
  rw [c.test_iff p (single_pattern i h)]
  rw [tier_dot (c.alt p) (z.allowed p) ne g (fun j n => x ▸ m j n)] at v
  exact v

structure Transfer (T S : Table V K) (A : Matrix V V K) (b : ℤ) : Prop where
  unit : IsUnit A.det
  compare : Respects T.q S.q A⁻¹
  choices : ∀ J, T.legal J → S.legal J ∧ S.fee J ≤ T.fee J + b
  change : S.map = Polar.basis A * T.map
  safe : S.Ordinary

theorem Transfer.away (t : Transfer T S A b) (a : T.Good h)
    (e : j ≠ h) (d : A i j ≠ 0) : S.q i ≤ T.q j + b := by
  have n : cut (A i) h j ≠ 0 := by simpa only [cut,if_neg e]
  obtain ⟨J,u,v,w⟩ := exposure a (cut_here ..) n
  obtain ⟨z,y⟩ := t.choices J u
  have p : Tests (S.state J) i (cut (A⁻¹ h) i) := by
    rw [Table.state,t.change,Matrix.mul_assoc]
    exact exchange_test t.unit (a.plane J) (a.even u) (fun g => n (congrFun g j)) w
  obtain ⟨k,g,m⟩ := show_position (t.safe.plane _) (t.safe.even z) p
  have r : k ≠ i := fun y => g (by rw [y,cut_here])
  have l := t.safe.estimate z m
  rw [pattern_bill r] at l
  have c := t.compare (i:=h) (j:=k) (by simpa only [cut,if_neg r] using g)
  omega


end
end FastLDMI.Rise
