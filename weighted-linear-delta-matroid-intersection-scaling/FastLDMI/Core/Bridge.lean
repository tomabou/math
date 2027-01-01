import FastLDMI.Core.Maximum
import FastLDMI.Accounting.Budget

/-!
# From a physical principal pivot to the fixed-price accounting

Both availability and the entire gap function are transported. The
matrices and prices are the states. Masks and the accounting State are
views used in the proof.
-/

open Finset LDMI
open LDMI.Check
open scoped symmDiff

namespace FastLDMI

namespace Bits

variable {V : Type}

def flag [DecidableEq V] (s : Finset V) : Mask V := fun x => decide (x ∈ s)

def set [Fintype V] (b : Mask V) : Finset V := univ.filter fun x => b x

@[simp] theorem mem [Fintype V] (b : Mask V) (x : V) : x ∈ set b ↔ b x = true := by
  simp [set]

@[simp] theorem flag_true [DecidableEq V] (s : Finset V) (x : V) :
    flag s x = true ↔ x ∈ s := by simp [flag]

@[simp] theorem set_flag [Fintype V] [DecidableEq V] (s : Finset V) : set (flag s) = s := by
  ext; simp

@[simp] theorem flag_set [Fintype V] [DecidableEq V] (b : Mask V) : flag (set b) = b := by
  funext x; simp [flag]

@[simp] theorem set_zero [Fintype V] : set (Mask.empty : Mask V) = ∅ := by
  ext; simp [Mask.empty]

@[simp] theorem flag_empty [DecidableEq V] : flag (∅ : Finset V) = Mask.empty := by
  funext x; simp [Mask.empty,flag]

theorem size [Fintype V] [DecidableEq V] (b : Mask V) {xs : List V}
    (nodup : xs.Nodup) (all : ∀ i, i ∈ xs) :
    Mask.sz xs b = (set b).card := by
  have e : (xs.filter b).toFinset = set b := by ext; simp [all]
  rw [Mask.sz, ← List.toFinset_card_of_nodup (nodup.filter _), e]

theorem active [Fintype V] (b : Mask V) : Mask.active b ↔ (set b).Nonempty := by
  simp [Mask.active,Finset.Nonempty]

theorem contains [Fintype V] (b c : Mask V) : Mask.contains b c ↔ set c ⊆ set b := by
  simp [Mask.contains,Finset.subset_iff]

theorem disj [Fintype V] (b c : Mask V) : Mask.disj b c ↔ Disjoint (set b) (set c) := by
  simp [Mask.disj,disjoint_left]

theorem join [Fintype V] [DecidableEq V] (b c : Mask V) :
    set (Mask.join b c) = set b ∪ set c := by ext; simp [Mask.join]

theorem toggle [Fintype V] [DecidableEq V] (b c : Mask V) :
    set (Mask.toggle b c) = set b ∆ set c := by
  ext x
  simp only [Mask.toggle,mem,mem_symmDiff]
  cases b x <;> cases c x <;> decide

theorem inter [Fintype V] [DecidableEq V] (b c : Mask V) :
    set (fun i => b i && c i) = set b ∩ set c := by ext; simp

end Bits

namespace Chart

open Bits
variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [Field K]
  {S : Chart T I K} {t u : Finset T} {d e : Finset I}
  {B : Mat (Axes T I) K} {L : CutList T}

def view (S : Chart T I K) (nn : S.nonneg) : State T I where
  valid b c := S.valid (Bits.set b) (Bits.set c)
  gap b c := S.gap (Bits.set b) (Bits.set c)
  dual _ _ v := nn _ _ v

omit [DecidableEq T] [DecidableEq I] in
theorem view_tight (nn : S.nonneg) (b : Mask T) (c : Mask I) :
    (S.view nn).tight b c ↔ S.tight (Bits.set b) (Bits.set c) := Iff.rfl

theorem view_flags (nn : S.nonneg) :
    (S.view nn).tight (flag t) (flag d) ↔ S.tight t d := by simp [view_tight]

theorem view_max (nn : S.nonneg) (h : S.saturated t d) :
    (S.view nn).maximalAt (flag t) (flag d) := by
  refine ⟨(view_flags nn).mpr h.1,?_⟩
  intro f hf k
  rw [view_tight,set_flag] at hf
  rw [contains,set_flag] at k
  rw [← h.2 _ hf k,flag_set]

/-- Actual pivot and observation at fee a match the archived transition. -/
theorem Step.view_advance (h : S.Step t d B) (nn : S.nonneg) (xs : List I)
    (nd : xs.Nodup) (cov : ∀ i, i ∈ xs) (a : ℕ) :
    (S.forward B t d a).view (h.next_nonneg nn a) =
      (S.view nn).advance xs (flag t) (flag d) a := by
  unfold view State.advance
  congr 1
  · funext b c
    apply propext
    simp only [h.next_valid, Bits.disj,Bits.join,Bits.toggle,set_flag]
  · funext b c
    simp only [h.next_gap,Bits.join,Bits.toggle,set_flag,Check.fee,
      Bits.size _ nd cov,Bits.inter]

theorem Step.no_neutral (h : S.Step t d B) (nn : S.nonneg)
    (sat : S.saturated t d) {a : ℕ} (pos : 0 < a)
    (neu : (S.forward B t d a).tight ∅ e) : e = ∅ := by
  let xs := (univ : Finset I).toList
  have nd : xs.Nodup := nodup_toList _
  have cov : ∀ i, i ∈ xs := by simp [xs]
  have ht := (view_flags (h.next_nonneg nn a)).mpr neu
  rw [h.view_advance nn xs nd cov a,flag_empty] at ht
  have hz := Check.no_neutral cov pos (view_max nn sat) ht
  rw [Bits.active, set_flag,not_nonempty_iff_eq_empty] at hz
  exact hz

end Chart
end FastLDMI
