import FastLDMI.Arms.Offers
import FastLDMI.Core.Batch

/-! # Terminal supports and real pair masks at the root -/
open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Polar.Layout
open FastLDMI.Arms Polar.Bundle

variable {T I G K : Type} [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I]
    [Fintype G] [DecidableEq G] [Field K] (L : Layout T I G K)

def outer (t : Finset T) := slide (tight L.q L.B) * turn K (t.image Sum.inl)
def gate (t : Finset T) := accepts L.heads (L.outer t)
def labels (d : Finset I) := Arms.parts L.group (axes ∅ d)
def allowed (A : Allowed L.group) (d : Finset I) := ∀ i, A i (L.labels d i)
def arms (t : Finset T) (A : Allowed L.group) := offer L.heads (L.tables t) A
def unpack (d : ∀ i, Finset (Part L.group i)) := (paste L.group d).toRight.toLeft

omit [Fintype G] [Field K] in
theorem unpack_labels (d : Finset I) : L.unpack (L.labels d) = d := by
  rw [unpack,labels,restore_parts]
  ext; simp

omit [Fintype G] [Field K] in
theorem labels_le {d e : Finset I} :
    (∀ i, L.labels d i ⊆ L.labels e i) ↔ d ⊆ e := by
  rw [labels,labels,Arms.parts_subset,axes_subset]
  simp

variable {L} {S : Chart T I K} {t : Finset T} {A : Allowed L.group}

namespace Models
variable (m : L.Models S)
include m

theorem gate_context (t : Finset T) : Context (tests L.heads K) (L.gate t) :=
  accepts_context ((slide_iso (tight_alt m.contact L.q)).mul (turn_iso ..)) _

theorem real_iff (live : t ⊆ S.live) (d : Finset I) :
    Real (L.arms t A) (L.gate t) (L.labels d) ↔ L.allowed A d ∧ S.tight t d := by
  let J := axes (∅ : Finset T) d
  have legal : (L.collection t).legal J := (m.legal t live J).mpr ⟨d,rfl⟩
  have e := ((m.realization t live).equality legal)
  rw [m.prices t live,m.amount live] at e
  unfold J at e legal
  rw [m.pairs t live, Layout.support] at e
  unfold collection at legal e
  rw [arms,gate,labels,real_parts (m.full t live),and_iff_right legal]
  rw [outer,← e]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨reg,val⟩
    exact ⟨⟨live,reg⟩,sub_eq_zero.mpr (by omega)⟩
  rintro ⟨⟨_,reg⟩,eq⟩
  have := sub_eq_zero.mp eq
  exact ⟨reg,by omega⟩

theorem real_unpack (live : t ⊆ S.live) {d : ∀ i, Finset (Part L.group i)}
    (ok : Real (L.arms t A) (L.gate t) d) :
    L.labels (L.unpack d) = d ∧ L.allowed A (L.unpack d) ∧ S.tight t (L.unpack d) := by
  let v := paste L.group d
  have legal : (L.collection t).legal v := by
    obtain ⟨x,_,a⟩ := ok
    intro i
    rw [show cut L.group i v = d i from cut_paste ..]
    exact (a i).2.1
  obtain ⟨e,y⟩ := (m.legal t live v).mp legal
  have k : L.labels e = d := by
    rw [labels,← y]; exact restore ..
  rw [← k,L.unpack_labels]
  exact ⟨rfl,(m.real_iff live e).mp (by rwa [k])⟩

end Models
end FastLDMI.Polar.Layout
