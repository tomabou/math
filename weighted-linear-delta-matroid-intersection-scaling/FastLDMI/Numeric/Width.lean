import FastLDMI.Numeric.Parity
import FastLDMI.Numeric.Limits

/-!
# From local width trials to a simultaneous price move

The ceilings are computed by scans. The width trial only supplies the
same-position tests. For unit movements no trial is needed. An actual
width is determined uniquely by the tests, including ties at a ceiling.
-/

namespace FastLDMI.Numeric.Tree

open Finset LDMI Scaling

variable {T V I K : Type} [Fintype T] [Fintype I] [Field K] [DecidableEq T]
    {B : Tree T V} {S : Chart T I K} {d d' : V → ℕ} {P : Finset V}
    {ind : Bool} {upper : V → Option ℕ} {v w : V}

namespace Width

theorem compare (a : B.Width S P ind upper d) (b : B.Width S P ind upper d')
    (v : V) : d v ≤ d' v := by
  by_cases hv : v ∈ P
  · have le (w : V) (hw : w ∈ P)
        (hit : upper w = some (d' w) ∨ B.AtGap S w (2*(d' w : ℤ))) : d w ≤ d' w := by
      rcases hit with h|h
      · exact a.bound _ hw _ h
      · have := a.safe _ hw _ h
        omega
    cases ind with
    | true => exact le _ hv (b.localEvent rfl _ hv)
    | false =>
      obtain ⟨w,hw,hit⟩ := b.event rfl
      rw [a.shared rfl _ hv _ hw,b.shared rfl _ hv _ hw]
      exact le _ hw hit
  · rw [a.off _ hv]; omega

theorem unique (a : B.Width S P ind upper d) (b : B.Width S P ind upper d') : d = d' :=
  funext fun v => le_antisymm (a.compare b v) (b.compare a v)

variable [DecidableEq V] {order : List V} {ceiling : Option ℕ}

variable (a : B.Width S P ind (B.limit ceiling order) d)
include a

theorem bound_edge (all : ∀ e, e ∈ order) (hv : v ∈ P) {e : V}
    (he : e ∈ B.incident v) : d v ≤ B.len e := by
  obtain ⟨m,eq,le⟩ := (B.least_limit ceiling order v).bound _ (Or.inr ⟨e,all _,he,rfl⟩)
  exact (a.bound _ hv _ eq).trans le

theorem bound_cap (hv : v ∈ P) {n : ℕ} (cap : ceiling = some n) : d v ≤ n := by
  obtain ⟨m,eq,le⟩ := (B.least_limit ceiling order v).bound _ (Or.inl cap)
  exact (a.bound _ hv _ eq).trans le

theorem legal (all : ∀ e, e ∈ order) (indep : B.Independent P) : B.Legal d := by
  intro e he
  by_cases hs : B.src e ∈ P
  · rw [a.off _ (indep _ he hs),Nat.add_zero]
    exact a.bound_edge all hs ((B.mem_incident _ _).mpr ⟨he,Or.inl rfl⟩)
  rw [a.off _ hs,Nat.zero_add]
  by_cases ht : B.dst e ∈ P
  · exact a.bound_edge all ht ((B.mem_incident _ _).mpr ⟨he,Or.inr rfl⟩)
  rw [a.off _ ht]
  exact Nat.zero_le _

theorem move [DecidableEq I] (all : ∀ e, e ∈ order) (indep : B.Independent P)
    (sh : B.Shape) (alt : Alt S.mat) (lo : S.lower B.cuts) :
    (S.priceUp (B.prices d)).lower (B.shorten d).cuts := by
  apply sh.lower alt lo (a.legal all indep)
  intro v g gap
  by_cases hv : v ∈ P
  · exact a.safe _ hv _ gap
  · obtain ⟨i,j,f,_,_,_,val,rfl⟩ := gap
    rw [a.off _ hv]
    simpa using lo.nonneg _ _ val

omit [Fintype T] [Fintype I] [Field K] [DecidableEq T] a in
theorem hit (localBound : B.limit ceiling order v = some (d v)) :
    ceiling = some (d v) ∨ ∃ e ∈ (B.shorten d).incident v, (B.shorten d).len e = 0 := by
  rcases (B.least_limit _ _ _).hit _ localBound with c|⟨e,_,he,len⟩
  · exact Or.inl c
  · refine Or.inr ⟨e,he,?_⟩
    change B.len e - (d (B.src e) + d (B.dst e)) = 0
    rcases ((B.mem_incident _ _).mp he).2 with h|h <;> rw [h] <;> omega

omit a in
theorem unit [DecidableEq I] {b z : I → ℤ} {o : Finset I}
    (sign : S.Signed (marked b z) o) (aligned : B.Aligned S.live S.price)
    (nn : S.nonneg) (stop : S.stopped) (positive : B.Positive)
    (nonempty : P.Nonempty) (order : List V) :
    B.Width S P false (B.limit (some 1) order) (fun v => if v ∈ P then 1 else 0) := by
  refine ⟨?_,?_,?_,?_,by simp,?_,?_⟩
  · intro v hv
    exact if_neg hv
  · intro v hv
    simp [hv]
  · intro v hv a h
    rw [limit_eq_one positive,Option.some.injEq] at h
    simp [hv,← h]
  · intro v hv g gap
    simpa [hv] using gap.pos sign aligned nn stop
  · intro _ v hv w hw
    simp [hv,hw]
  · obtain ⟨v,hv⟩ := nonempty
    exact fun _ => ⟨v,hv,Or.inl (by simp [hv,limit_eq_one positive])⟩

end Width

namespace Selection

variable [DecidableEq V] {h : ℕ} {size : V → ℕ} {r : Rule}
    (s : B.Selection S.live h size r P) (a : B.Width S P ind upper d)
include s a

theorem balance (sh : B.Shape) (legal : B.Legal d) :
    (∑ i ∈ S.live, d (B.pos i)) + (B.shorten d).lengthSum =
      B.lengthSum + B.gain d S.live := by
  apply sh.balance legal
  intro v _
  by_cases hv : v ∈ P
  · exact Or.inl (s.good _ hv)
  · exact Or.inr (a.off _ hv)

theorem no_gain (case3 : r = .individual) : B.gain d S.live = 0 := by
  apply sum_eq_zero
  intro v _
  by_cases hv : v ∈ P
  · have := ((s.individual case3).2 _ hv).2.1
    simp [excess,this]
  · simp [a.off _ hv]

theorem amount (shared : ind = false) (hv : v ∈ P) :
    B.gain d S.live = (∑ u ∈ P, B.excess S.live u) * d v := by
  rw [gain,← sum_subset s.subset (fun i _ hi => by rw [a.off _ hi,mul_zero]),sum_mul]
  exact sum_congr rfl (fun i hi => congrArg (_ * ·) (a.shared shared i hi v hv))

theorem rent (shared : ind = false) (caseC : r ≠ .individual) (hv : v ∈ P) :
    S.live.card * d v ≤ 16 * B.gain d S.live := by
  rw [s.amount a shared hv,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (s.common caseC)

end Selection
end FastLDMI.Numeric.Tree
