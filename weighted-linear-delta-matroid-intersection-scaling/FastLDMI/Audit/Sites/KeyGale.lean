import FastLDMI.Audit.Sites.Issue
import FastLDMI.Audit.Sites.StampedQueue
import FastLDMI.Audit.Sites.Gale

/-!
Retain the masks during the queue operations of the ambient scan.
The same `Card` type can be passed to recursive solvers whether the
mask came from Gale's full display or the local splitter.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Sparse
variable {P : List (Card V K)} {L : List (Label V K)} {Q : Roll V K} {z : Buffer V}
    {l r xs : List V}

def Directs (P : List (Card V K)) := ∀ x ∈ P, Direct x.keys

omit [Field K] in
theorem Directs.cards (v : Directs P) : Cards P := fun x h => (v x h).1

omit [Field K] in
theorem QueueCards.direct {G : Fin n → Fin n → Bool} {a : Fin n → ℕ}
    {s : Finset (Fin n)} {M : Fin n → Card V K}
    (q : QueueCards M G s a P m) (v : ∀ i, Direct (M i).keys) :
    Directs P := by
  induction q with
  | stop => simp [Directs]
  | push _ _ ih => exact List.forall_mem_cons.mpr ⟨v _,ih⟩

variable [DecidableEq K]

inductive ArrangeKeys (B : Matrix V V K) (Q : Roll V K) :
    List (Card V K) → ℕ → Prop
  | run {G a L k} : G = links B Q.board.chart → a = initial G.result univ →
      QueueCards Q.cards G.result univ a.result L k →
      ArrangeKeys B Q L (G.time+a.time+k+
        steps [.read,.jump,.read,.read,.read,.jump,.read,.jump,.read,.jump,.write])

theorem arrange_keys (q : ArrangeRows B Q.board L m) :
    ∃ P, ArrangeKeys B Q P m ∧ labels P = L := by
  cases q with
  | run e w t =>
    obtain ⟨P,p,rfl⟩ := lift_queue (M:=Q.cards) t
    exact ⟨_,.run e w p,rfl⟩

theorem ArrangeKeys.exact (v : Q.Good) (q : ArrangeKeys B Q P m) :
    ArrangeRows B Q.board (labels P) m ∧ Directs P := by
  cases q with
  | run e w t =>
    exact ⟨.run e w (t.exact (fun i => (v i).1)).1,t.direct v⟩

variable [Fintype V]

inductive GaleKeys (z : Buffer V) (d : Axis V) (l r : List V) (h : V → V)
    (B : Matrix V V K) (s : Finset V) (f : V → K) : List (Card V K) → List V → ℕ → Prop
  | run {w P k} : w = issueDisplay z d l r s ⟨h,B,f⟩ →
      ArrangeKeys B w.result P k →
      GaleKeys z d l r h B s f P w.result.rest
        (w.time+k+steps [.read,.read,.read,.read,.read,.read,.write,.write,.write,.jump,
          .read,.read,.read,.jump,.read,.write,.write])

theorem gale_keys (z : Buffer V) (q : GaleRows d l r h B s f L xs m) :
    ∃ P, GaleKeys z d l r h B s f P xs m ∧ labels P = L := by
  cases q with
  | run e w =>
    obtain ⟨_,a,b⟩ := issueDisplay_exact z d l r s ⟨h,B,f⟩
    rw [e,← a] at w
    obtain ⟨P,t,rfl⟩ := arrange_keys w
    rw [e,← a,← b]
    exact ⟨_,.run rfl t,rfl⟩

theorem GaleKeys.exact (q : GaleKeys z d l r h B s f P xs m) :
    GaleRows d l r h B s f (labels P) xs m ∧ Directs P := by
  cases q with
  | @run w P k e v =>
    subst w
    obtain ⟨y,a,b⟩ := issueDisplay_exact z d l r s ⟨h,B,f⟩
    obtain ⟨i,j⟩ := v.exact y
    have q := GaleRows.run (d:=d) (h:=h) (B:=B) (f:=f) (s:=s) (l:=l) (r:=r)
      (congrArg₂ Measured.mk a b) i
    exact ⟨q,j⟩

end FastLDMI.Audit.Sites
