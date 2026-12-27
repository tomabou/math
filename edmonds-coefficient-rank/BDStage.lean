import BDProfile

/-! # Finite bounds for homogeneous inputs by induction on fresh equations -/
set_option autoImplicit false
noncomputable section
namespace BoundedRank
open Filter
variable {d n m h : ℕ} {F : Type} [Field F] {s : Budget d}

theorem Stable.push {A B : Data d n F} (ok : Stable s h A B)
    {r : Rule d} (a : r.Holds A) (he : r.eqn ∈ s.2) (hg : r.guard ∈ s.2)
    (b : r.eqn.poly.totalDegree ≤ h) : r.Holds B := by
  intro f
  constructor
  · have nlit : ¬r.eqn.Lit A f := by
      unfold Test.Lit Rule.eqn
      simp only [onData_pack]
      exact fun nz => nz (a f).1
    by_contra bad
    apply nlit ((ok _ he f).2 b ?_)
    unfold Test.Lit Rule.eqn
    simpa only [onData_pack] using bad
  · exact (ok _ hg ((Fin.succOrderEmb _).trans f)).1 (a f).2

theorem lost_test [Infinite F] {U : Profile d} (ls : Listed U h s)
    {A B : Data d n F} (nb : n ≤ OI.pivotBound d h) (ok : Stable s h A B)
    (a : Done U h A) (b : ¬Done U h B) :
    ∃ p ∈ U.tests h n, onData A p = 0 ∧ onData B p ≠ 0 := by
  by_contra bad
  apply b
  have eq : ∀ p ∈ U.tests h n, onData A p ≠ 0 ↔ onData B p ≠ 0 := by
    intro p hp
    let i : Inc n n := OrderEmbedding.ofStrictMono _ (strictMono_id (α := Fin n))
    exact ⟨(ok ⟨n,p⟩ (ls _ nb p hp) i).1, fun e z => bad ⟨p,hp,z,e⟩⟩
  obtain ⟨u,v⟩ := U.agree h n A B eq
  exact fun p hp => (v p).mp (a p ((u p).mpr hp))

def Stage (U : Profile d) (base : ℕ) (hist : List (Rule d)) (s : Budget d) : Prop :=
  ∀ {K : Type} [Field K] [Infinite K] {m : ℕ} (A : Data d m K),
    s.1 ≤ m → Flat s A → Meets hist A →
      ∃ k, 0 < k ∧ k ≤ s.1 ∧ ∃ i : Inc k m, ∃ h, base ≤ h ∧ h ≤ s.1 ∧
        Adequate U s h (pull A i)

lemma stage (U : Profile d) (base : ℕ) (hist : List (Rule d)) :
    ∀ᶠ s : Budget d in atTop, Stage U base hist s := by
  classical
  induction hist using (OI.rule_restart_wf Rule.lead).induction with
  | h hist ih =>
    let h := base + hist.toFinset.sup (fun r => r.eqn.poly.totalDegree)
    have old : ∀ᶠ s : Budget d in atTop, ∀ r ∈ hist.toFinset,
        r.eqn ∈ s.2 ∧ r.guard ∈ s.2 := by
      exact (eventually_all_finset _).mpr fun r _ =>
        (eventually_test r.eqn).and (eventually_test r.guard)
    have progress : ∀ᶠ s : Budget d in atTop, ∀ k ∈ Finset.range (OI.pivotBound d h+1),
        ∀ p ∈ U.tests h k,
        ∀ {K : Type} [Field K] [Infinite K] {m : ℕ} (A : Data d m K),
        s.1 ≤ m → Flat s A → Meets hist A →
        ∀ (i : Inc k m) (B : Data d k K), Meets hist B →
        onData (pull A i) p = 0 → onData B p ≠ 0 →
        ∃ k, 0 < k ∧ k ≤ s.1 ∧ ∃ i : Inc k m, ∃ h, base ≤ h ∧ h ≤ s.1 ∧
          Adequate U s h (pull A i) := by
      apply (eventually_all_finset _).mpr
      intro k _
      apply (eventually_all_finset _).mpr
      intro p _
      obtain ⟨opts,got⟩ := offer hist p
      have next : ∀ᶠ s : Budget d in atTop, ∀ r ∈ opts, Novel hist r →
          r.eqn ∈ s.2 ∧ r.guard ∈ s.2 ∧ Stage U base (r :: hist) s := by
        apply (eventually_all_finset _).mpr
        intro r _
        by_cases hr : Novel hist r
        · filter_upwards [eventually_test r.eqn,eventually_test r.guard,
            ih (r :: hist) ⟨r,rfl,hr⟩] with s eqn guard child _
          exact ⟨eqn,guard,child⟩
        · exact Eventually.of_forall (fun _ u => (hr u).elim)
      filter_upwards [next] with s hs K _ _ m A big un am i B bm z nz
      obtain ⟨r,mem,fr,seen⟩ := got _ _ (am.pullback i) bm z nz
      obtain ⟨eqn,guard,child⟩ := hs r mem fr
      have vr := seen.pushforward.everywhere (un _ eqn) (un _ guard)
      apply child A big un
      intro g hg
      rcases List.mem_cons.mp hg with rfl|u
      · exact vr
      · exact am g u
    filter_upwards [old,progress,eventually_listed U h,eventually_size h,
      eventually_size (d := d) (OI.pivotBound d h)] with s olds ps ls hh bb
    intro K _ _ m A big un am
    obtain ⟨k,pos,kb,i,done⟩ := homogeneous_stop U h ls un (bb.trans big)
    by_cases yes : Adequate U s h (pull A i)
    · exact ⟨k,pos,kb.trans bb,i,h,Nat.le_add_right _ _,hh,yes⟩
    unfold Adequate at yes
    push_neg at yes
    obtain ⟨B,ok,bad⟩ := yes
    obtain ⟨p,hp,z,nz⟩ := lost_test ls kb ok done bad
    apply ps k (Finset.mem_range.mpr (Nat.lt_succ_of_le kb)) p hp A big un am i B _ z nz
    intro r hr
    have mem := List.mem_toFinset.mpr hr
    obtain ⟨eqn,guard⟩ := olds r mem
    exact ok.push ((am r hr).pullback i) eqn guard
      ((Finset.le_sup (f := fun r => r.eqn.poly.totalDegree) mem).trans (Nat.le_add_left _ _))


end BoundedRank
