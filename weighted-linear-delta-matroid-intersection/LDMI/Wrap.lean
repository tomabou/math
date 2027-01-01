import LDMI.Seat

/-! Verification of the insertion formula (8), including cancellations
of old tight edges. -/
open Finset
open scoped symmDiff
namespace LDMI.Wrap

variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W}
  {P U : Finset V} {b k h i j x g : V}
set_option linter.unusedSectionVars false

variable (w : Wrap I r P U b x g)
include w
local notation "s" => r.wrap I.f P U b x g
local notation "t" => I.f.mate b
local notation "B" => r.extend I.f U b x g

theorem altB : Alt B := w.old.alt.border w.ne ..
theorem e_bt : B b t = r.A x g := border_bt w.ne
theorem e_b (hi : i ∈ r.live I.f) : B b i = if i ∈ U then r.A x i else 0 :=
  border_b (w.lb hi) (w.lt hi)
theorem e_t (hi : i ∈ r.live I.f) : B t i = if i ∈ U then 0 else r.A g i :=
  border_t w.ne (w.lb hi) (w.lt hi)
theorem e_old (hi : i ∈ r.live I.f) (hj : j ∈ r.live I.f) : B i j = r.A i j :=
  border_old w.old.alt (w.lb hi) (w.lt hi) (w.lb hj) (w.lt hj)
theorem nonzero : r.A x g ≠ 0 := w.tight.1
theorem bt : Edge B b t := by rw [Edge,w.e_bt]; exact w.nonzero
theorem alt : Alt (s).A := w.altB.pivot ..
theorem pp : Pivot B {b,t} (s).A := pivot_correct w.altB w.bt

theorem entry_bt : (s).A b t = -(r.A x g)⁻¹ :=
  (pivot_bt w.altB w.bt).trans (by rw [w.e_bt])
theorem entry_b (hi : i ∈ r.live I.f) :
    (s).A b i = if i ∈ U then 0 else r.A g i / r.A x g := by
  refine (pivot_b w.altB w.bt (w.lb hi) (w.lt hi)).trans ?_
  rw [w.e_t hi,w.e_bt]; split <;> simp
theorem entry_t (hi : i ∈ r.live I.f) :
    (s).A t i = if i ∈ U then -r.A x i / r.A x g else 0 := by
  refine (pivot_t w.altB w.bt (w.lb hi) (w.lt hi)).trans ?_
  rw [w.e_b hi,w.e_bt]; split <;> simp
theorem entry (hi : i ∈ r.live I.f) (hj : j ∈ r.live I.f) :
    (s).A i j = r.A i j + (B t i * B b j - B b i * B t j) / r.A x g :=
  (pivot_old w.altB (w.lb hi) (w.lt hi) (w.lb hj) (w.lt hj)).trans
    (by rw [w.e_bt,w.e_old hi hj])
theorem same (hi : i ∈ r.live I.f) (hj : j ∈ r.live I.f) (e : i ∈ U ↔ j ∈ U) :
    (s).A i j = r.A i j := by
  rw [w.entry hi hj,w.e_t hi,w.e_t hj,w.e_b hi,w.e_b hj]
  by_cases nj : j ∈ U <;> simp [e,nj]
theorem cross (hi : i ∈ r.live I.f) (ni : i ∉ U) (hj : j ∈ U) :
    (s).A i j = r.A i j - r.A i g * r.A x j / r.A x g := by
  have lj := w.part_live hj
  rw [w.entry hi lj,w.e_t hi,w.e_t lj,w.e_b hi,w.e_b lj,w.old.alt.skew g i]
  simp [ni,hj]; ring
theorem kill (hj : j ∈ U) : (s).A x j = 0 := by
  rw [w.cross w.live w.out hj,mul_div_cancel_left₀ _ w.nonzero,sub_self]
theorem isolate (hi : i ∈ r.live I.f) (ni : i ∉ U) : (s).A i g = 0 := by
  rw [w.cross hi ni w.enter,mul_div_cancel_right₀ _ w.nonzero,sub_self]

theorem fix (hi : i ∈ r.live I.f)
    (a : i ∈ U → r.A x i = 0) (c : i ∉ U → r.A i g = 0) :
    (s).A b i = 0 ∧ (s).A t i = 0 ∧ ∀ j ∈ r.live I.f, (s).A i j = r.A i j := by
  have u : B b i = 0 := by rw [w.e_b hi]; split; apply a ‹_›; rfl
  have v : B t i = 0 := by rw [w.e_t hi]; split; rfl; exact w.old.alt.rev (c ‹_›)
  refine ⟨(pivot_b w.altB w.bt (w.lb hi) (w.lt hi)).trans (by simp [v]),
    (pivot_t w.altB w.bt (w.lb hi) (w.lt hi)).trans (by simp [u]),?_⟩
  intro j hj
  simp [w.entry hi hj,u,v]

theorem repr : Represents I s := by
  intro Z hZ
  have sub : I.f.aux r.d.cuts ∪ Z ⊆ r.live I.f :=
    union_subset w.old.aux_live (hZ.trans (union_subset w.old.roots_live w.old.real_live))
  refine (w.pp.reg w.altB w.alt _).trans ?_
  rw [w.cuts,Frame.aux_insert]
  have eq : ({b,t} : Finset V) ∆ (insert b (insert t (I.f.aux r.d.cuts)) ∪ Z) =
      I.f.aux r.d.cuts ∪ Z := by have := w.free; grind
  rw [eq]
  exact (reg_congr (fun _ hi _ hj => w.e_old (sub hi) (sub hj))).trans (w.old.repr Z hZ)

theorem bal : Balanced I s := by
  refine ⟨?_,?_⟩
  · intro i hi
    rw [w.a (w.old.real_live hi),w.a (w.old.real_live (w.old.good.frame.paired.mem hi))]
    exact w.old.bal.pair i hi
  · intro k hk
    rw [w.cuts,mem_insert] at hk
    rcases hk with eq|hk
    · subst k; rw [w.ab,w.atip,w.zero,add_neg_cancel]
    rw [w.a (w.old.bud_live hk),w.a (w.old.tip_live hk),w.q hk]
    exact w.old.bal.bud k hk

theorem slack_old (hi : i ∈ r.live I.f) (hj : j ∈ r.live I.f) :
    (s).d.slack i j = r.d.slack i j := by
  rw [Dual.slack,w.a hi,w.a hj,w.dist_old hi hj]; rfl
theorem slack_b (hi : i ∈ r.live I.f) (ni : i ∉ U) :
    (s).d.slack i b = r.d.slack i g := by
  unfold Dual.slack
  rw [w.a hi,w.ab,w.dist_b hi,w.dist hi ni w.enter]
  linarith only [w.tight.2,w.dist w.live w.out w.enter]
theorem slack_t (hi : i ∈ U) :
    (s).d.slack i t = r.d.slack x i := by
  have h := w.part_live hi
  unfold Dual.slack
  rw [w.a h,w.atip,w.dist_t h,w.dist w.live w.out hi]
  ring
theorem split (hi : i ∈ r.live I.f) (ni : i ∉ U) (hj : j ∈ U) :
    r.d.slack i j = r.d.slack i g + r.d.slack x j := by
  unfold Dual.slack
  rw [w.dist hi ni hj,w.dist hi ni w.enter,w.dist w.live w.out hj]
  linarith only [w.tight.2,w.dist w.live w.out w.enter]

theorem factors (hi : i ∈ r.live I.f) (ni : i ∉ U) (hj : j ∈ U)
    (ch : (s).A i j ≠ r.A i j) : Edge r.A i g ∧ Edge r.A x j := by
  by_contra h
  unfold Edge at h
  have z : r.A i g * r.A x j = 0 := by rw [mul_eq_zero]; tauto
  exact ch (by rw [w.cross hi ni hj,z,zero_div,sub_zero])

theorem cross_tight (hi : i ∈ r.live I.f) (ni : i ∉ U) (hj : j ∈ U)
    (ch : ¬ ((s).d.Tight (s).A i j ↔ r.d.Tight r.A i j)) :
    r.d.Tight r.A i g ∧ r.d.Tight r.A x j := by
  have lj := w.part_live hj
  rw [Dual.tight_iff,Dual.tight_iff,w.slack_old hi lj,Edge,Edge] at ch
  obtain ⟨a,c⟩ := w.factors hi ni hj (fun e => ch (by rw [e]))
  have p := w.old.valid.nn_slack hi w.g_live a
  have q := w.old.valid.nn_slack w.live lj c
  have z : r.d.slack i j = 0 := by tauto
  rw [w.split hi ni hj] at z
  rw [Dual.tight_iff,Dual.tight_iff]
  exact ⟨⟨a,by linarith⟩,⟨c,by linarith⟩⟩

theorem cross_ok (hi : i ∈ r.live I.f) (ni : i ∉ U) (hj : j ∈ U)
    (e : Edge (s).A i j) : 0 ≤ r.d.slack i j := by
  by_cases h : (s).A i j = r.A i j
  · exact w.old.valid.nn_slack hi (w.part_live hj) (by rwa [Edge,← h])
  obtain ⟨a,c⟩ := w.factors hi ni hj h
  rw [w.split hi ni hj]
  exact add_nonneg (w.old.valid.nn_slack hi w.g_live a)
    (w.old.valid.nn_slack w.live (w.part_live hj) c)

theorem old_ok (hi : i ∈ r.live I.f) (hj : j ∈ r.live I.f)
    (e : Edge (s).A i j) : 0 ≤ (s).d.slack i j := by
  rw [w.slack_old hi hj]
  by_cases h : i ∈ U ↔ j ∈ U
  · rw [Edge,w.same hi hj h] at e
    exact w.old.valid.nn_slack hi hj e
  by_cases n : i ∈ U
  · rw [show r.d.slack i j = r.d.slack j i by unfold Dual.slack; rw [r.d.symm,add_comm]]
    exact w.cross_ok hj (by tauto) n (w.alt.flip e)
  exact w.cross_ok hi n (by tauto) e

theorem bud_iff_edge (hi : i ∈ r.live I.f) :
    Edge (s).A i b ↔ i ∉ U ∧ Edge r.A i g := by
  rw [Edge,w.alt.skew,neg_ne_zero,w.entry_b hi,w.old.alt.skew g i]
  split <;> simp_all only [Edge,not_true_eq_false,false_and,ne_eq,not_false_eq_true,true_and,
    neg_eq_zero,div_eq_zero_iff,w.nonzero,or_false]

theorem tip_iff_edge (hi : i ∈ r.live I.f) :
    Edge (s).A i t ↔ i ∈ U ∧ Edge r.A x i := by
  rw [Edge,w.alt.skew,neg_ne_zero,w.entry_t hi]
  split <;> simp_all only [Edge,not_true_eq_false,false_and,ne_eq,true_and,
    neg_eq_zero,div_eq_zero_iff,w.nonzero,or_false]

theorem bud_tight (hi : i ∈ r.live I.f) :
    (s).d.Tight (s).A i b ↔ i ∉ U ∧ r.d.Tight r.A i g := by
  rw [Dual.tight_iff,Dual.tight_iff,w.bud_iff_edge hi]
  by_cases h : i ∈ U
  · simp [h]
  simp [h,w.slack_b hi h]

theorem tip_tight (hi : i ∈ r.live I.f) :
    (s).d.Tight (s).A i t ↔ i ∈ U ∧ r.d.Tight r.A x i := by
  rw [Dual.tight_iff,Dual.tight_iff,w.tip_iff_edge hi]
  by_cases h : i ∈ U
  · simp [h,w.slack_t h]
  simp [h]

theorem parent : (s).d.Tight (s).A x b := (w.bud_tight w.live).mpr ⟨w.out,w.tight⟩
theorem child : (s).d.Tight (s).A t g :=
  (s).d.flip w.alt ((w.tip_tight w.g_live).mpr ⟨w.enter,w.tight⟩)

theorem valid : (s).d.Valid (s).A ((s).live I.f) := by
  have old : ∀ i ∈ r.live I.f, ∀ j ∈ (s).live I.f, Edge (s).A i j →
      (s).d.distance i j ≤ (s).d.a i + (s).d.a j := by
    intro i hi j hj e
    apply sub_nonneg.mp
    change 0 ≤ (s).d.slack i j
    rw [w.new_live,mem_insert,mem_insert] at hj
    rcases hj with h|h|hj
    · subst j
      obtain ⟨n,m⟩ := (w.bud_iff_edge hi).mp e
      rw [w.slack_b hi n]
      exact w.old.valid.nn_slack hi w.g_live m
    · subst j
      obtain ⟨n,m⟩ := (w.tip_iff_edge hi).mp e
      rw [w.slack_t n]
      exact w.old.valid.nn_slack w.live hi m
    exact w.old_ok hi hj e
  refine ⟨?_,?_⟩
  · intro k hk
    rw [w.cuts,mem_insert] at hk
    rcases hk with eq|hk
    · subst k; rw [w.zero]
    rw [w.q hk]; exact w.old.valid.pos k hk
  intro i hi j hj e
  by_cases m : i ∈ r.live I.f
  · exact old i m j hj e
  by_cases n : j ∈ r.live I.f
  · rw [(s).d.symm,add_comm]; exact old j n i hi (w.alt.flip e)
  have h : (s).d.distance b t ≤ (s).d.a b + (s).d.a t :=
    ((w.lam.bt_dist w.cut).trans (w.bal.bud b w.cut).symm).le
  have ht : (s).d.distance t b ≤ (s).d.a t + (s).d.a b := by rw [(s).d.symm,add_comm]; exact h
  have ne := w.alt.ne e
  rw [w.new_live] at hi hj
  grind

theorem bag_same (hk : k ∈ r.d.cuts) (nk : k ∉ P)
    (hi : i ∈ r.d.bag k) (hj : j ∈ r.d.bag k) : (s).A i j = r.A i j :=
  w.same (w.old.bag_live hk hi) (w.old.bag_live hk hj) (w.seat.align hk nk hi hj)

theorem shut (hk : k ∈ r.d.cuts) (nk : k ∉ P)
    (hi : i ∈ r.d.bag k) (cl : ∀ j ∈ r.live I.f, j ∉ r.d.bag k → r.A i j = 0)
    (hj : j ∈ (s).live I.f) (nj : j ∉ r.d.bag k) : (s).A i j = 0 := by
  have x0 : i ∈ U → r.A x i = 0 := fun a => w.old.alt.rev
    (cl _ w.live (fun e => w.out ((w.seat.align hk nk e hi).mpr a)))
  have g0 : i ∉ U → r.A i g = 0 := fun a =>
    cl _ w.g_live (fun e => a ((w.seat.align hk nk hi e).mpr w.enter))
  obtain ⟨u,v,m⟩ := w.fix (w.old.bag_live hk hi) x0 g0
  rw [w.new_live,mem_insert,mem_insert] at hj
  rcases hj with e|e|hj
  · subst j; exact w.alt.rev u
  · subst j; exact w.alt.rev v
  rw [m j hj]; exact cl j hj nj

theorem up_bud (hk : k ∈ P) :
    (s).A b k = 0 ∧ (s).A t k = 0 ∧ ∀ j ∈ r.live I.f, (s).A k j = r.A k j :=
  w.fix (w.old.bud_live (w.seat.sky hk)) (fun e => False.elim (w.seat.bud hk e))
    (fun _ => w.old.norm.bud _ (w.seat.sky hk) _ (w.seat.under k hk w.enter)
      (fun e => w.seat.tip k hk (e ▸ w.enter)))

theorem norm : Normal I.f (s).d (s).A ((s).live I.f) := by
  refine ⟨?_,?_,?_⟩
  · intro k hk
    rw [w.cuts,mem_insert] at hk
    rcases hk with eq|hk
    · subst k; rw [Edge,w.entry_bt,neg_ne_zero]; exact inv_ne_zero w.nonzero
    rw [Edge,w.same (w.old.bud_live hk) (w.old.tip_live hk)
      (by by_cases h : k ∈ P
          · exact iff_of_false (w.seat.bud h) (w.seat.tip k h)
          · exact w.seat.align hk h (r.d.center k) (r.d.under k (w.old.lam.tip hk)))]
    exact w.old.norm.edge k hk
  · intro k hk i hi ni ne
    rw [w.cuts,mem_insert] at hk
    rcases hk with eq|hk
    · subst k
      rw [w.inside] at ni
      rw [w.new_live] at hi
      have hl : i ∈ r.live I.f := by grind
      rw [w.entry_t hl,if_neg (by grind)]
    by_cases hp : k ∈ P
    · rw [w.under hp] at ni
      rw [w.new_live] at hi
      have hl : i ∈ r.live I.f := by grind
      have h : i ∉ r.d.inside k := by grind
      rw [w.same (w.old.tip_live hk) hl
        (iff_of_false (w.seat.tip k hp) (fun e => h (w.seat.under k hp e)))]
      exact w.old.norm.tip k hk i hl h ne
    rw [w.rest hk hp] at ni
    exact w.shut hk hp (r.d.under k (w.old.lam.tip hk))
      (fun _ hl hn => w.old.tip_zero hk hl hn) hi (by simp [ne,ni])
  · intro k hk i hi ne
    rw [w.cuts,mem_insert] at hk
    rcases hk with eq|hk
    · subst k
      rw [w.inside,mem_insert] at hi
      have m := hi.resolve_left ne
      rw [w.entry_b (w.part_live m),if_pos m]
    by_cases hp : k ∈ P
    · rw [w.under hp,mem_insert,mem_insert] at hi
      obtain ⟨a,c,m⟩ := w.up_bud hp
      rcases hi with e|e|hi
      · subst i; exact w.alt.rev a
      · subst i; exact w.alt.rev c
      rw [m _ (w.old.body hk hi)]
      exact w.old.norm.bud k hk i hi ne
    rw [w.rest hk hp] at hi
    rw [w.bag_same hk hp (r.d.center k) (r.d.under k hi)]
    exact w.old.norm.bud k hk i hi ne

theorem keeps (hk : k ∈ r.d.cuts) (nk : k ∉ P) : Keeps I.f r s k := by
  refine ⟨w.rest hk nk,w.unchanged hk nk,?_,?_,?_,?_⟩
  · intro h hh
    obtain ⟨m,n⟩ := Dual.mem_below.mp hh
    exact w.rest m (fun p => nk (w.seat.up w.old.lam hk p n))
  · intro h hh
    rw [w.q (Dual.mem_below.mp hh).1]; exact id
  · intro i hi j hj
    rw [Dual.tight_iff,Dual.tight_iff,Edge,
      w.bag_same hk nk (r.d.under k hi) (r.d.under k hj),
      w.slack_old (w.old.body hk hi) (w.old.body hk hj)]
    rfl
  · intro i hi _ cl j hj nj
    by_cases ne : j = k
    · subst j
      rw [w.bag_same hk nk (r.d.under k hi) (r.d.center k)]
      exact cl _ (w.old.bud_live hk) nj
    exact w.shut hk nk (r.d.under k hi) (fun _ hl hn => cl _ hl (fun e => hn (r.d.under k e)))
      hj (by simp [ne,nj])

theorem ordinary : Ordinary I s :=
  ⟨w.old.good,w.old.req,w.old.choice,w.alt,w.lam,w.repr,w.norm,w.bal,w.valid⟩

end LDMI.Wrap
