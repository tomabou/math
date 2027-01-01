import FastLDMI.Numeric.Dynamic.UpperBill

/-!
# Reducing a marked batch to one bounded-cap attempt

The attempt either rules out every positive augmentation or returns
one saturated exchange. A short success must certify exhaustion at
the allowed pair bound. Neither a full batch nor an amortized bound
on the number of searches is assumed.
-/

open Finset LDMI LDMI.Check

namespace FastLDMI.Numeric.Dynamic.Doubling

open Machine Dispatch Scaling

variable {t m : ℕ} {I K X : Type}
    {D : Data (Fin t) I} {W : Views (Fin t) (Fin m) I K X}
    {A : Mat (Axes (Fin t) I) K} {b : I → ℤ}
    {run : Attempt t m X} {B : HeapTree t m} {C : Cache t m X}
    {x y v : X} {q : Cap} {a c fee top k g p : ℕ}

variable [Fintype I] [DecidableEq I] [Field K]

def Result (D : Data (Fin t) I) (x : Face (Fin t) I K) (q : Cap)
    (y : Face (Fin t) I K) (g k : ℕ) : Prop :=
  (g = 0 ∧ k = 0 ∧ x.chart.stopped ∧ y = x) ∨
    ∃ U d M, x.chart.Step U d M ∧ x.chart.saturated U d ∧
      U.card = 2*g ∧ 0 < g ∧ g ≤ q.goal ∧
      (g < q.goal → x.chart.exhaustedAt U d (Chart.capBound D q)) ∧
      k = d.card ∧ y = x.markedPivot M U d

def Paid (C : Cache t m X) (top : ℕ) (B : HeapTree t m) (x y : X) (a budget : ℕ) :=
  ∀ z : Zone, C.active z ⟨B,x⟩ → C.height ⟨B,x⟩ ≤ top → z.high = true →
    C.active z ⟨B,y⟩ ∧ C.height ⟨B,y⟩ ≤ C.height ⟨B,x⟩ ∧
    a + C.reserve z ⟨B,y⟩ ≤ C.reserve z ⟨B,x⟩ + budget

structure Spec (D : Data (Fin t) I) (W : Views (Fin t) (Fin m) I K X)
    (A : Mat (Axes (Fin t) I) K) (b : I → ℤ) (run : Attempt t m X)
    (C : Cache t m X) (fee top : ℕ) : Prop where
  deterministic : Task.Deterministic run
  pos : 0 < D.M
  rate : 0 < fee
  cover : t ≤ D.M^2
  one : ∀ {B x}, W.ok B x → Valid A b B (W.face x) →
    Chart.Seen (W.face x).marks (W.face x).origin → ∀ q : Cap, q.goal ≤ D.M^2 →
    ∃ v g p k, run (B,x,q.goal,Chart.capBound D q) (v,g) p ∧ W.ok B v ∧
      Result D (W.face x) q (W.face v) g k ∧
      Paid C top B x v p (fee*allowance D.M q g k)

variable (impl : Spec D W A b run C fee top)

omit [Fintype I] [DecidableEq I] in
theorem paid_once (h : Paid C top B x y p (fee*allowance D.M q g k))
    (pos : 0 < D.M) (rate : 0 < fee) (size : g ≤ q.goal) (width : 2*g ≤ D.M^2) :
    Paid C top B x y (overhead D q g+p+advance q g) (1024*fee*(D.M*q.root+k)) := by
  intro z on room high
  obtain ⟨active,h₀,cost⟩ := h z on room high
  exact ⟨active,h₀,single pos rate size width cost⟩

include impl

theorem Spec.loop (ok : W.ok B x) (valid : Valid A b B (W.face x))
    (seen : Chart.Seen (W.face x).marks (W.face x).origin)
    (size : q.goal ≤ D.M^2) :
    ∃ y a r, Loop D run B x q y a ∧ W.ok B y ∧
      Face.Marked D (W.face x) q (W.face y) r ∧
      Paid C top B x y a (1024*fee*subtotal D.M r) := by
  suffices aux : ∀ n : ℕ, ∀ x : X, ∀ q : Cap,
      (W.face x).chart.live.card ≤ n → W.ok B x → Valid A b B (W.face x) →
      Chart.Seen (W.face x).marks (W.face x).origin → q.goal ≤ D.M^2 →
      ∃ y a r, Loop D run B x q y a ∧ W.ok B y ∧
        Face.Marked D (W.face x) q (W.face y) r ∧
        Paid C top B x y a (1024*fee*subtotal D.M r) from
    aux _ _ _ le_rfl ok valid seen size
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x q left good val flags limit
    obtain ⟨v,g,p,k,h,kv,done,pay⟩ := impl.one good val flags q limit
    have go : call D run B x q v g p := by rw [call,header_value]; exact h
    rcases done with ⟨rfl,rfl,stop,out⟩|⟨U,d,M,step,sat,gain,pos,small,short,rfl,out⟩
    · refine ⟨_,_,lastTry q,.finish go,kv,?_,?_⟩
      · rw [out]; exact .failed stop
      · have paid := paid_once pay impl.pos impl.rate (Nat.zero_le _) (by simp)
        intro z on room hi
        obtain ⟨active,h₀,cost⟩ := paid z on room hi
        refine ⟨active,h₀,?_⟩
        simp only [subtotal,lastTry] at cost ⊢
        omega
    · have sub := step.chosen.1.1
      have le := card_le_card sub
      have terms : (W.face x).chart.live.card ≤ D.M^2 :=
        (card_le_univ _).trans (by simpa using impl.cover)
      have width : 2*g ≤ D.M^2 := by omega
      have paid := paid_once pay impl.pos impl.rate small width
      have val' : Valid A b B (W.face v) := by
        rw [out,Face.record_eq flags]
        exact (val.pivot step).watch _
      have flags' : Chart.Seen (W.face v).marks (W.face v).origin := by
        rw [out]
        exact Chart.seen_record _ _
      have limit' : (Chart.afterCap q g).goal ≤ D.M^2 := by
        unfold Chart.afterCap
        split
        · rw [Cap.double]
          omega
        · exact Nat.pow_pos impl.pos
      have drop : (W.face v).chart.live.card < n := by
        rw [out]
        change ((W.face x).chart.live \ U).card < n
        rw [card_sdiff_of_subset sub]
        omega
      obtain ⟨y,a,r,tail,store,suf,cost⟩ := ih _ drop v _ le_rfl kv val' flags' limit'
      refine ⟨_,_,addStep q d.card g r,.more go pos tail,store,
        .more step sat gain pos small short ?_,?_⟩
      · rw [out] at suf; exact suf
      · intro z on room hi
        obtain ⟨on',h₀,pre⟩ := paid z on room hi
        obtain ⟨on'',h₁,post⟩ := cost z on' (h₀.trans room) hi
        refine ⟨on'',h₁.trans h₀,?_⟩
        rw [combine,Nat.mul_add]
        omega

theorem Spec.total (ok : W.ok B x) (valid : Valid A b B (W.face x))
    (seen : Chart.Seen (W.face x).marks (W.face x).origin) :
    ∃ y a r, batch D run (B,x) y a ∧ W.ok B y ∧
      Face.Marked D (W.face x) start (W.face y) r ∧
      Paid C top B x y a (1024*fee*upper D.M r) := by
  obtain ⟨y,a,r,h,k,tr,cost⟩ := impl.loop ok valid seen
    (q:=start) (Nat.pow_pos impl.pos)
  refine ⟨y,4+a+1,r,⟨a,h,rfl⟩,k,tr,?_⟩
  intro z on room hi
  obtain ⟨out,h₀,p⟩ := cost z on room hi
  exact ⟨out,h₀,wrapper impl.pos impl.rate p⟩

end FastLDMI.Numeric.Dynamic.Doubling
