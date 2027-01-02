import NR15.SweepScan.Choose

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Rake

open NR53 NR53.Front NR15.Scan Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {i j k l n m h r t : ℕ} {a : Desk F} {x : Front.Data F}
  {z : Front.Job F} {K : Mem Bool} {σ w : Mem ℕ}
variable {c : Window} {d : Desk F} {e : Window}

theorem fits (g : Sound x) (h : ℕ) : Fit x h (choose x h) := by
  refine ⟨g.valid,?_,?_,?_,?_,?_,?_⟩
  · intro i
    rcases picked x h i with u|⟨_,_,_,v,w,d,y,z⟩
    · rw [u,u]
    have b : inside x h (Scan.repr x (choose x h) i) := by simp [inside,w,d]
    rw [Scan.repr,ite_eq_left v,choose,ite_eq_left v,ite_eq_left b,y]
    exact z.symm
  · intro i
    rcases picked x h i with u|⟨u,_,_,v,_⟩
    · rw [u]
    exact iff_of_true v u
  · intro i
    rcases picked x h i with u|⟨_,_,_,_,_,_,u,_⟩
    · rw [u]
    simpa [tone] using u
  · intro i
    rcases picked x h i with u|⟨_,p,_,_,q,_⟩
    · rw [u]
    exact q.trans p.symm
  · intro j v i
    have b := (g.names j v).2
    rcases picked x h i with u|⟨_,p,t,_,q,r,_⟩
    · rw [u]
    constructor
    · intro e
      rw [e,b] at q
      exact (r (e.trans q)).elim
    · intro e
      rw [e,b] at p
      exact (t (e.trans p)).elim
  · intro i v
    rcases picked x h i with u|⟨_,p,_⟩
    · simp [keep,u] at v
    exact p

def outside (f : Mem ℕ) (n h : ℕ) :=
  #((range n).filter fun i => f i ≠ h)

theorem few (x : Front.Data F) (h n : ℕ) (p : n ≤ x.1.1) :
    cells (keep x (choose x h)) n ≤ outside x.2.1 n h + 3 := by
  let a := (range n).filter fun i => x.2.1 i ≠ h
  let d : Finset ℕ := {h, sample x h true, sample x h false}
  have l : #d ≤ 3 := by
    dsimp only [d]
    exact (card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_insert_le _ _).trans (by simp)))
  refine le_trans (b:=#(a ∪ d)) (card_le_card ?_) ((card_union_le ..).trans (Nat.add_le_add_left l _))
  intro i z
  obtain ⟨u,v⟩ := mem_filter.mp z
  by_cases q : x.2.1 i = h
  · apply mem_union_right
    by_cases b : i = h
    · simp [d,b]
    have y := of_decide_eq_true v
    rw [Scan.repr,ite_eq_left ((mem_range.mp u).trans_le p),choose,ite_eq_left ((mem_range.mp u).trans_le p),
      ite_eq_left (show inside x h i by simp [inside,q,b])] at y
    cases z : tone x i <;> rw [z] at y <;> simp [d,y]
  exact mem_union_left _ (mem_filter.mpr ⟨u,q⟩)


end NR15.Rake
