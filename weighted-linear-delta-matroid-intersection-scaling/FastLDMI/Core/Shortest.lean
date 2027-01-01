import FastLDMI.Core.Origin

/-!
# Shortest exchanges at a fixed price

The estimates use supports rather than walks. This covers unweighted
alternating tables with arbitrary contacts by setting all fees and
prices to zero. No bipartite representation is assumed.
-/
open LDMI Finset
open scoped symmDiff

namespace FastLDMI.Chart
variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [Field K]
  {B : Mat (Axes T I) K} {S U V : Chart T I K} {t u : Finset T} {d e : Finset I}
  {k n g a : ℕ}

/-- Every two-terminal increase uses at least k pairs. -/
def distanceAtLeast (S : Chart T I K) (k : ℕ) : Prop :=
  ∀ v f, S.tight v f → v.card = 2 → k ≤ f.card

structure Shortest (S : Chart T I K) (k g : ℕ) (t : Finset T) (d : Finset I) : Prop where
  lower : S.distanceAtLeast k
  chosen : S.tight t d
  terms : t.card = 2*g
  flips : d.card = g*k

/-- No further extension at the shortest distance with the current
terminals and pairs all retained. -/
def Blocked (S : Chart T I K) (k g : ℕ) (t : Finset T) (d : Finset I) :=
  ∀ u e, S.tight u e → t ⊆ u → d ⊆ e →
    u.card = 2*(g+1) → e.card = (g+1)*k → False

theorem distanceAtLeast.support (h : S.distanceAtLeast k) (a : Alt S.mat) (nn : S.nonneg)
    (chosen : S.tight t d) : t.card * k ≤ 2*d.card := by
  refine chosen.induction a nn (P := fun v f => v.card * k ≤ 2*f.card) ?_ ?_
  · intro v _ f _ tight sz
    rcases sz with eq|eq
    · simp [eq]
    have b := h _ _ tight eq
    rw [eq]; omega
  · intro v w f l dv df hv hw
    rw [card_union_of_disjoint dv,card_union_of_disjoint df,add_mul]; omega

structure Descend (S : Chart T I K) (t : Finset T) (d : Finset I) (U : Chart T I K) :
    Prop where
  chosen : S.tight t d
  alt : Alt U.mat
  nonneg : U.nonneg
  live : U.live = S.live \ t
  exactSupport : ∀ v f, U.tight v f ↔ Disjoint t v ∧ S.tight (t ∪ v) (d ∆ f)

theorem Step.descend (st : S.Step t d B) (nn : S.nonneg) :
    S.Descend t d (S.forward B t d 0) :=
  ⟨st.chosen,st.newAlt,st.next_nonneg nn 0,rfl,fun _ _ => st.next_unmarked⟩

namespace Descend

theorem refl (alt : Alt S.mat) (nn : S.nonneg) : S.Descend ∅ ∅ S := by
  refine ⟨S.tight_empty,alt,nn,by simp,?_⟩
  intro v f
  simp [show (∅ : Finset I) ∆ f = f by ext; grind]

theorem trans (h : S.Descend t d U) (l : U.Descend u e V) :
    S.Descend (t ∪ u) (d ∆ e) V := by
  obtain ⟨dis,good⟩ := (h.exactSupport u e).mp l.chosen
  refine ⟨good,l.alt,l.nonneg,?_,?_⟩
  · rw [l.live,h.live]; ext; grind
  · intro v f
    rw [l.exactSupport,h.exactSupport,union_assoc,symmDiff_assoc,← and_assoc]
    exact and_congr_left' (by grind)

theorem maximum (a : Alt S.mat) (nn : S.nonneg) (h : S.Descend t d U)
    (done : U.stopped) : S.maximum t d := by
  obtain ⟨A,st⟩ := h.chosen.step a
  apply st.max_of_stopped nn
  intro v f hv
  exact done v f ((h.exactSupport v f).mpr (st.next_unmarked.mp hv))

end Descend


namespace Shortest
variable (h : S.Shortest k g t d)
include h

theorem comparison (alt : Alt S.mat) (nn : S.nonneg) (desc : S.Descend t d U)
    (more : U.tight u e) (terms : u.card = 2*a) :
    a*k + 2*(d ∩ e).card ≤ e.card := by
  obtain ⟨dis,both⟩ := (desc.exactSupport u e).mp more
  have b := h.lower.support alt nn both
  rw [card_union_of_disjoint dis,h.terms,terms,add_mul,mul_assoc,mul_assoc] at b
  have x := card_xor d e
  rw [h.flips] at x
  omega

theorem preserve (alt : Alt S.mat) (nn : S.nonneg) (desc : S.Descend t d U) :
    U.distanceAtLeast k := by
  intro v f tight two
  have c := h.comparison alt nn desc tight (a := 1) two
  omega

theorem combine (alt : Alt S.mat) (nn : S.nonneg) (desc : S.Descend t d U)
    (more : U.tight u e) (terms : u.card = 2*a) (flips : e.card = a*k) :
    Disjoint d e ∧ S.Shortest k (g+a) (t ∪ u) (d ∪ e) := by
  obtain ⟨dis,both⟩ := (desc.exactSupport u e).mp more
  have c := h.comparison alt nn desc more terms
  have dsep : Disjoint d e := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  rw [xor_union dsep] at both
  refine ⟨dsep,h.lower,both,?_,?_⟩
  · rw [card_union_of_disjoint dis,h.terms,terms,mul_add]
  · rw [card_union_of_disjoint dsep,h.flips,flips,add_mul]

theorem strict (alt : Alt S.mat) (nn : S.nonneg) (desc : S.Descend t d U)
    (block : S.Blocked k g t d) : U.distanceAtLeast (k+1) := by
  intro v f tight two
  have c := h.preserve alt nn desc v f tight two
  rcases c.eq_or_lt with eq | lt
  · obtain ⟨_,both⟩ := h.combine alt nn desc tight (a := 1) two (by omega)
    exact (block _ _ both.chosen subset_union_left subset_union_left both.terms both.flips).elim
  · exact lt

theorem sharp (alt : Alt S.mat) (nn : S.nonneg) (pos : 0 < g)
    (bound : S.distanceAtLeast n) : n ≤ k := by
  have b := bound.support alt nn h.chosen
  rw [h.terms,h.flips,← mul_assoc] at b
  exact Nat.le_of_mul_le_mul_left b (by omega)

end Shortest
end FastLDMI.Chart
