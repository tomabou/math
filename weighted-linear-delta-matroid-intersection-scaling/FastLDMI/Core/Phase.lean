import FastLDMI.Core.Shortest
import FastLDMI.Accounting.Adaptive
import Mathlib.Data.Nat.Sqrt

/-!
# Blocking phases and physical supports

A schedule can be stopped after any number of stages. This includes
threshold stopping. The two quantities used in the running time analysis
are the number of additions and the sum of the sizes of pivot supports.
-/
open LDMI Finset
open scoped symmDiff

namespace FastLDMI

structure Phase where
  len : ℕ
  gains : ℕ
  deriving Repr

namespace Phase

def flips (p : Phase) := p.gains * p.len
def bill (p : Phase) := p.gains * (p.len+1)
def root (p : Phase) := Nat.sqrt p.gains
def total (f : Phase → ℕ) (xs : List Phase) := (xs.map f).sum
@[simp] theorem nil (f : Phase → ℕ) : total f [] = 0 := rfl
@[simp] theorem cons (f : Phase → ℕ) (p : Phase) (xs : List Phase) :
    total f (p::xs) = f p + total f xs := by simp [total]

/-- Two combinatorial invariants of a run. -/
inductive Profile (R M : ℕ) : ℕ → List Phase → Prop
  | nil (base) : Profile R M base []
  | step {p : Phase} {base xs}
      (pos : 0 < p.gains) (le : base ≤ p.len)
      (width : (p.gains + total gains xs)*p.len ≤ R)
      (more : Profile R M (if p.len < M then p.len+1 else p.len) xs) :
      Profile R M base (p::xs)

end Phase

namespace Chart
open Phase
variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [Field K]
  {B : Mat (Axes T I) K} {S U V : Chart T I K} {t u : Finset T} {d e : Finset I}
  {q R k n g a M H : ℕ} {o : Finset I} {xs : List Phase}

/-- Each intermediate support is relative to the table at the entrance
to that stage. The output indices are relative to the first table. -/
inductive Stages (M H : ℕ) : Finset I → Chart T I K → Finset T → Finset I →
    Chart T I K → List Phase → Prop
  | done (o : Finset I) (Q : Chart T I K) : Stages M H o Q ∅ ∅ Q []
  | pivot {Q P V : Chart T I K} {o : Finset I} {v f w l} {p : Phase} {ps}
      (below : o.card < H)
      (short : Q.Shortest p.len p.gains v f)
      (pos : 0 < p.gains)
      (desc : Q.Descend v f P)
      (block : p.len < M → Q.Blocked p.len p.gains v f)
      (more : Stages M H (o ∆ f) P w l V ps) :
      Stages M H o Q (v ∪ w) (f ∆ l) V (p::ps)

namespace Stages

theorem descend (h : Stages M H o S t d U xs) (alt : Alt S.mat) (nn : S.nonneg) :
    S.Descend t d U := by
  induction h with
  | done => exact Descend.refl alt nn
  | pivot _ _ _ next _ _ ih => exact next.trans (ih next.alt next.nonneg)

theorem terminal_count (h : Stages M H o S t d U xs) (alt : Alt S.mat) (nn : S.nonneg) :
    t.card = 2 * total gains xs := by
  induction h with
  | done => simp
  | @pivot Q P V o v f w l p ps _ sh _ next _ more ih =>
    have ht := (more.descend next.alt next.nonneg).chosen
    have sep := ((next.exactSupport w l).mp ht).1
    rw [card_union_of_disjoint sep,sh.terms,ih next.alt next.nonneg,Phase.cons,mul_add]

theorem maximum (h : Stages M H o S t d U xs) (alt : Alt S.mat) (nn : S.nonneg)
    (stop : U.stopped) : S.maximum t d :=
  (h.descend alt nn).maximum alt nn stop

theorem tail_bound (h : Stages M H o S t d U xs) (alt : Alt S.mat) (nn : S.nonneg)
    (lb : S.distanceAtLeast k) : total gains xs * k ≤ d.card := by
  have c := lb.support alt nn (h.descend alt nn).chosen
  rw [h.terminal_count alt nn,mul_assoc] at c
  omega


theorem profile (h : Stages M H o S t d U xs) (alt : Alt S.mat) (nn : S.nonneg)
    (lb : S.distanceAtLeast k) (size : min (Fintype.card I) (H + (o ∆ d).card) ≤ R) :
    Profile R M k xs := by
  induction h generalizing k with
  | done => exact .nil _
  | @pivot Q P V b v f w l p ps below sh pos next block more ih =>
    have ascend : P.distanceAtLeast (if p.len < M then p.len+1 else p.len) := by
      split
      · exact sh.strict alt nn next (block ‹_›)
      · exact sh.preserve alt nn next
    have rest := ih next.alt next.nonneg ascend (by rw [symmDiff_assoc]; exact size)
    refine .step pos (sh.sharp alt nn pos lb) ?_ rest
    have here : Stages M H b Q (v ∪ w) (f ∆ l) V (p::ps) :=
      .pivot below sh pos next block more
    rw [← Phase.cons]
    apply (here.tail_bound alt nn sh.lower).trans
    apply le_trans _ size
    have b₁ := card_xor b (b ∆ (f ∆ l))
    rw [xor_cancel] at b₁
    exact le_min (card_le_univ _) (by omega)

end Stages
end Chart
end FastLDMI
