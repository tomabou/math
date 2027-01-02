import NR53.ReserveCalls

/-! Replay any successful ascent with its incremental reports. The endpoint, exact number of pulls and all the book entries are preserved. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ}
open Front
variable {d : Ids} {f : ℕ → ℕ}
open Matrix Skew Skew.Hubs Skew.Hubs.Delayed Classical
variable {U H : Type} [Fintype H] [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {M : Table F H (Fin n)}
  {L : Posted F (Fin n)} {σ : Fin n → ℕ}
  {p : Pane F} {q : Index} {u : Stick F} {z y : Fin n → F} {a b : Fin n}
variable {g₀ g₁ : H} {o : Log F} {d₀ : I → ℝ}
variable {r₀ r₁ : Dir} {x₀ : Data F} {h₀ : Header} {f₀ : ℕ → Prop}
variable {v w v₀ v₁ : Desk F H (Fin n)} {A B : Set (Fin n)} {P : Fin n → Prop}
variable {z₀ z₁ : Office F}
variable {d₁ d₂ d₃ : Ids} {N O : Table F H (Fin n)} {D₀ : Fin n → Prop}

theorem Ascent.stop (h : Ascent q k i z₀ z₁ 0) :
    z₀ = z₁ ∧ check (launch z₀ q k i) = false := by
  unfold Ascent at h
  generalize a : launch z₀ q k i = x at h
  generalize b : launch z₁ q k i = y at h
  cases h with
  | halt t => exact ⟨congrArg Prod.fst (a.trans b.symm),a.symm ▸ t⟩

theorem Ascent.loop (h : Ascent q k i z₀ z₁ (t+1)) :
    check (launch z₀ q k i) = true ∧ Ascent q k i (climb z₀ k i) z₁ t := by
  unfold Ascent at h
  cases h with
  | more p v => exact ⟨p,v⟩

theorem Implements.trace_existing (m₀ : Implements R z₀ k v)
    (g : Delayed.Good E A P v) (h : a ∈ A) (p : R.permits v.M a)
    (c : ¬v.L.used a) (b : Covers D q v.L a (axis F a))
    (t₀ : Ascent q k a.val z₀ z₁ t) (d₁ : Ids) :
    ∃ w d₂, Delayed.Chain R A P v w t ∧ Calls q k a.val z₀ z₁ t d₁ d₂ ∧
      Released R v.M w.M d₁ d₂ ∧ Implements R z₁ k w ∧ w.L = v.L ∧
      R.permits w.M a ∧ ¬w.L.used a ∧ ¬Pressure D R w.M w.L w.order a := by
  induction t generalizing d₁ v z₀ with
  | zero =>
    obtain ⟨rfl,u⟩ := t₀.stop
    exact ⟨v,d₁,.nil,.halt u,.static (.refl _),m₀,rfl,p,c,
      fun l => Bool.noConfusion (u.symm.trans ((m₀.check_ok b).mpr l))⟩
  | succ t ih =>
    obtain ⟨e,f⟩ := t₀.loop
    have t' := (m₀.check_ok b).mp e
    obtain ⟨j,u,d,r⟩ := m₀.climbs g.frame p t'
    have y : Delayed.Move R A P v (v.pullAt R a j) := .rise h p c t' u d
    let e' := jot z₀ k (jot z₀ k d₁ a.val) (boss z₀ k a.val-1)
    have m : Released R v.M (v.pullAt R a j).M d₁ e' := by
      have q' : boss z₀ k a.val = j.val+1 := by
        rw [boss,m₀.card_eq]
        change z₀.1.2.1 (v.M (R.ofAxis a)).time = _
        rw [← d,m₀.writes.back _ u]
      unfold e';rw [q',Nat.add_sub_cancel]
      exact m₀.pull_announced g.frame.toSheet _ _ _
    obtain ⟨w,D,l,q₀,s,i,x,a',b',c'⟩ := ih r (g.follow y) (g.permits y _ p) c b f e'
    refine ⟨w,D,?_,.more e q₀,m.trans s,i,x,a',b',c'⟩
    rw [Nat.add_comm]
    exact (Delayed.Chain.step .nil y).trans l

/-! Test eligibility and prior publication directly from the public header. Any two logical states represented by the same memory agree on eligibility. -/
section

def can (o : Office F) (k i : ℕ) : Bool :=
  let h := card o k i
  !decide (h.2.1 = 0) && if h.2.2 then !decide (i = h.1) else decide (i = o.1.1.1.2.1 i)

def candidate (o : Office F) (k i : ℕ) : Bool :=
  can o k i && !(o.1.1.2.1 i).1

namespace Implements
variable (m₀ : Implements R z₀ k v)
include m₀

theorem can_iff (a : Fin n) :
    can z₀ k a.val = true ↔ R.permits v.M a := by
  simp only [can,m₀.card_eq,title,Bool.and_eq_true,Bool.not_eq_true',
    decide_eq_false_iff_not,m₀.writes.data.hub,permits,Cell.live,← Nat.ne_zero_iff_zero_lt]
  by_cases h : (v.M (R.ofAxis a)).wide <;> simp [h,Fin.val_inj]

theorem wide_iff (a : Fin n) :
    (card z₀ k a.val).2.2 = true ↔ (v.M (R.ofAxis a)).wide := by
  rw [m₀.card_eq];simp [title]

theorem candidate_iff (a : Fin n) :
    candidate z₀ k a.val = true ↔ R.permits v.M a ∧ ¬v.L.used a := by
  rw [candidate,Bool.and_eq_true,m₀.can_iff,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
    m₀.writes.book.flag]

theorem transfer (r : Implements R z₀ k w) (h : Released R M v.M d₁ d₂) :
    Released R M w.M d₁ d₂ := by
  have e (l : H) : (v.M l).wide ↔ (w.M l).wide := by
    have t := (m₀.wide_iff (R.hub l)).symm.trans (r.wide_iff (R.hub l))
    rwa [R.own] at t
  refine ⟨h.keep,fun k b => (e k).mp (h.wide k b),?_⟩
  intro i c p
  rcases h.each i ((m₀.can_iff i).mp ((r.can_iff i).mpr c)) p with b|⟨l,u,a⟩
  · exact .inl b
  · exact .inr ⟨l,(e _).mp u,a⟩

end Implements

end

/-! Every accepted physical transaction admits exactly the same update with notifications. Its auxiliary work list covers every newly permitted axis. -/
theorem Implements.tell (m₀ : Implements R z₀ k v) (m₁ : Implements R z₁ k w)
    (g : Delayed.Good E A P v) (h : a ∈ A) (p : R.permits v.M a)
    (c : ¬v.L.used a) (b : Covers D q v.L a (axis F a))
    (d : DoneAt q k a.val z₀ z₁ t)
    (cov : ∀ v', Delayed.Chain R A P v v' t → v'.L = v.L →
      Covers D q v'.L a (R.ray v'.M a)) (d₁ : Ids) :
    ∃ d₂, Broadcast q k a.val z₀ z₁ t d₁ d₂ ∧ Released R v.M w.M d₁ d₂ := by
  obtain ⟨y,u,e⟩ := d.process
  obtain ⟨v',d',p',q',r,s,l,z,j,a'⟩ := m₀.trace_existing g h p c b u d₁
  have g' := p'.good g
  have m := cov _ p' l
  obtain ⟨y',_,s'⟩ := s.adds g'.frame z a' j g'.fresh m
  have o := s.ready_list g'.frame z a' j m
  have f := s.many_announced g'.frame.toSheet o y' d'
  subst z₁
  exact ⟨reports y q k a.val d',⟨d.bound,y,d',q',rfl,rfl⟩,s'.transfer m₁ (r.trans f)⟩

/-! Index the axes of each original part by a bucket of their individual numbers. Constructing the buckets visits each axis only once. -/
section
variable {X₀ : Data F} {G : Posted F (Fin n)} {A₀ A₁ : Set (Fin n)}
  {Y₀ Y₁ : Mem Bool}

abbrev Bins := Mem Ids
def nil : Ids := (0,fun _ => 0)
def bins (f : Mem ℕ) := scan (fun _ => nil)
  (fun i z => store z (f i) (pushId i (z (f i))))

def groups (x : Data F) := bins x.2.1 x.1.1

theorem bins_own (f : Mem ℕ) (i j m : ℕ) :
    occurs (bins f m j) i ↔ i < m ∧ f i = j := by
  induction m with
  | zero => simp [bins,scan,nil,occurs]
  | succ m ih =>
    change occurs (store (bins f m) (f m) (pushId m (bins f m (f m))) j) i ↔ _
    by_cases h : j = f m
    · subst j;rw [store_same,occurs_push,ih];grind
    · rw [store_other _ _ h,ih];grind

theorem bins_volume (f : Mem ℕ) (m : ℕ) (W : Finset ℕ) :
    ∑ j ∈ W, (bins f m j).1 ≤ m := by
  induction m with
  | zero => simp [bins,scan,nil]
  | succ m ih =>
    have v : (∑ j ∈ W, (bins f (m+1) j).1) ≤
        ∑ j ∈ W, ((bins f m j).1 + if j = f m then 1 else 0) := by
      apply sum_le_sum
      intro j _
      change (store (bins f m) (f m) (pushId m (bins f m (f m))) j).1 ≤ _
      by_cases e : j = f m
      · subst j;rw [store_same,ite_eq_left rfl];exact le_rfl
      rw [store_other _ _ e,ite_eq_right e,Nat.add_zero]
    rw [sum_add_distrib] at v
    exact v.trans (Nat.add_le_add ih (by simp;split <;> omega))

theorem groups_own (m : InputOK R X₀) (i : Fin n) :
    occurs (groups X₀ (addr R (R.ofAxis i))) i.val := by
  rw [groups,bins_own,m.length]
  exact ⟨i.isLt,m.hub i⟩

end

end NR53.Reserve
