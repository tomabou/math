import NR15.Root.RelaySingle

/-! A relay insertion preserves feasibility, failure and the unique
lexicographic optimum, including arbitrary external row-number gaps. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Relay.Wired
open DP Finset
variable {F : Type} [Field F] {P Q R V D : Finset ℕ} {A : Columns F} {a b x y : Col F}
  {i j h k : ℕ} (u : Wired R V D h k A a b)
include u

theorem unused (s : P ⊆ R) (d : ¬(P ∩ D).Nonempty) :
    accepts V D h k A a b P ↔ Pair V A a b P := by
  have outside (i) (hi : i ∈ P) : i ∉ D := fun r => d ⟨i,mem_inter.mpr ⟨hi,r⟩⟩
  have set (i) (hi : i ∈ P) : i ∈ insert h V ↔ i ∈ V := by simp [u.ne (s hi)]
  have same (j i) (hj : j ∈ P) (hi : i ∈ P) : move D h k A j i = A j i := by
    simp [move,carry,u.ne (s hj),u.ne (s hi),outside _ hi]
  have eq (f : Col F) (i) (hi : i ∈ P) : carry D h k f i = f i := by
    simp [carry,u.ne (s hi),outside _ hi]
  exact ⟨change s set (fun j hj i => same j i (mem_inter.mp hj).1) (eq a) (eq b),
    change s (fun i hi => (set _ hi).symm)
      (fun j hj i hi => (same j i (mem_inter.mp hj).1 hi).symm)
      (fun i hi => (eq a i hi).symm) (fun i hi => (eq b i hi).symm)⟩

theorem up (s : P ⊆ R) (w : Pair V A a b P) : accepts V D h k A a b (lift D h P) := by
  unfold lift
  split
  · rename_i t
    obtain ⟨j,hj⟩ := t
    obtain ⟨pj,dj⟩ := mem_inter.mp hj
    apply (u.single s (j:=j) ⟨pj,dj,?_⟩).mpr w
    intro i pi di
    exact distinct_row w pi pj
      (fun l hl => (u.same _ (mem_inter.mp hl).2 i di).trans
        (u.same _ (mem_inter.mp hl).2 j dj).symm)
      ((u.top _ di).trans (u.top _ dj).symm)
      ((u.bottom _ di).trans (u.bottom _ dj).symm)
  rename_i t
  exact (u.unused s t).mpr w

theorem hit (w : accepts V D h k A a b Q) : h ∈ Q ↔ (Q ∩ D).Nonempty := by
  constructor
  · intro m
    obtain ⟨j,hj,dj⟩ := present w (mem_inter.mpr ⟨m,mem_insert_self _ _⟩)
    exact ⟨j,mem_inter.mpr ⟨hj,by by_contra f; simp [move,wire,f] at dj⟩⟩
  rintro ⟨j,hj⟩
  obtain ⟨pj,dj⟩ := mem_inter.mp hj
  by_contra e
  have ne := u.ne (u.live dj)
  have v := w.inject (Pi.single j 1)
    (fun l hl => by
      have n : l ≠ h := fun r => e (r ▸ (mem_inter.mp hl).1)
      simp [read_single pj,move,n,carry,ne,dj])
    (by simp [read_single pj,carry,ne,dj]) (by simp [read_single pj,carry,ne,dj]) j pj
  exact one_ne_zero (by simpa using v : (1:F) = 0)

theorem down (s : Q ⊆ insert h R) (w : accepts V D h k A a b Q) :
    (Q.erase h) ⊆ R ∧ Pair V A a b (Q.erase h) ∧ lift D h (Q.erase h) = Q := by
  have inside : Q.erase h ⊆ R := fun _ hi =>
    (mem_insert.mp (s (mem_erase.mp hi).2)).resolve_left (mem_erase.mp hi).1
  refine ⟨inside,?_⟩
  by_cases e : h ∈ Q
  · obtain ⟨j,hj⟩ := (u.hit w).mp e
    obtain ⟨pj,dj⟩ := mem_inter.mp hj
    have ne := u.ne (u.live dj)
    have p : j ∈ Q.erase h := mem_erase.mpr ⟨ne,pj⟩
    have m : Touch (Q.erase h) D j := by
      refine ⟨p,dj,?_⟩
      intro i pi di
      have n := u.ne (u.live di)
      exact distinct_row w (mem_erase.mp pi).2 pj
        (fun l _ => by by_cases t : l = h <;> simp [move,t,wire,dj,di,carry,ne,n])
        (by simp [carry,ne,n,dj,di]) (by simp [carry,ne,n,dj,di])
    refine ⟨(u.single inside m).mp ?_,?_⟩
    · rwa [insert_erase e]
    rw [lift,ite_eq_left (show (Q.erase h ∩ D).Nonempty from ⟨j,mem_inter.mpr ⟨p,dj⟩⟩),
      insert_erase e]
  have d := mt (u.hit w).mpr e
  rw [erase_eq_of_notMem e] at inside ⊢
  exact ⟨(u.unused inside d).mp w,ite_eq_right d⟩

theorem best (w : Best R (Pair V A a b) P) :
    Best (insert h R) (accepts V D h k A a b) (lift D h P) := by
  refine ⟨u.sub w.sub,u.up w.sub w.ok,?_⟩
  intro Q s e
  obtain ⟨small,test,eq⟩ := u.down s e
  rw [← eq]
  exact (u.covers w.sub small).mpr (w.top _ small test)

theorem erase_best (w : Best (insert h R) (accepts V D h k A a b) Q) :
    Best R (Pair V A a b) (Q.erase h) := by
  obtain ⟨small,test,eq⟩ := u.down w.sub w.ok
  refine ⟨small,test,?_⟩
  intro P s e
  apply (u.covers small s).mp
  rw [eq]
  exact w.top _ (u.sub s) (u.up s e)

theorem failure :
    (¬ ∃ Q ⊆ insert h R, accepts V D h k A a b Q) ↔
    (¬ ∃ P ⊆ R, Pair V A a b P) := by
  apply not_congr
  constructor
  · rintro ⟨Q,s,w⟩
    obtain ⟨m,t,_⟩ := u.down s w
    exact ⟨_,m,t⟩
  rintro ⟨P,s,w⟩
  exact ⟨_,u.sub s,u.up s w⟩

end NR15.Root.Relay.Wired
