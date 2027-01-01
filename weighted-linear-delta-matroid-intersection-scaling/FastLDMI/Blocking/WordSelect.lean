import FastLDMI.Blocking.WordCode

/-!
Selecting a compressed menu while keeping exact back pointers. The
number of retained words at a grade is bounded by the number of usable
original coordinates at that grade.
-/

namespace FastLDMI.Blocking.Word
open Sparse LDMI MM
open Sparse.Step (fee)

abbrev Token (X K W : Type) := Word X K × W

variable {X K W : Type} [Field K] [DecidableEq X] [Fintype X]

def vector (e : Token X K W) := decode e.1

def Silent (z : X → K) (L : List (Token X K W)) :=
  ∀ e ∈ L, test z (vector e) = 0

structure Menu (L S : List (Token X K W)) : Prop where
  sub : S.Sublist L
  tests : ∀ z, Silent z S ↔ Silent z L
  used : ∀ e ∈ S, ∃ x, vector e x ≠ 0
  bound : ∀ T : Finset X, (∀ e ∈ L, Supp T (vector e)) → S.length ≤ T.card

def encode : Encode (Token X K W) X K := Prod.fst

theorem silent_iff (z : X → K) (L : List (Token X K W)) :
    Silent z L ↔ Solves (form encode) L z := by
  have eq (e : Token X K W) : test z (vector e) = form encode e z :=
    test_decode encode e z
  simp only [Silent,Solves,eq]

theorem fresh {S : List (Token X K W)} (f : Free (form encode) S)
    (e : Token X K W) (he : e ∈ S) : ∃ x, vector e x ≠ 0 := by
  induction f with
  | nil => simp at he
  | cons t h ih =>
    rcases List.mem_cons.mp he with rfl|k
    · obtain ⟨z,_,nz⟩ := h
      rw [← test_decode] at nz
      by_contra! zero
      exact nz (show test z (vector _) = 0 from by simp [test,zero])
    exact ih k

theorem menu {L S : List (Token X K W)} (h : Choice (form encode) L S) : Menu L S where
  sub := h.sub
  tests z := by
    rw [silent_iff,silent_iff]
    exact ⟨h.full _,fun u => u.sub h.sub.subset⟩
  used := fresh h.free
  bound T t := h.free.length (form_linear _) fun e he =>
    local_form _ _ (t e (h.sub.subset he))

variable [DecidableEq K] {n : ℕ}

def compress (L : List (Token (Fin n) K W)) :=
  selectRun Sparse.Step.snd.left () L

theorem compress_spec (L : List (Token (Fin n) K W)) :
    Menu L (compress L).value ∧ (compress L).cost ≤ 1110*(1+L.length)*fee n := by
  let p : Step K n (Unit × Token (Fin n) K W) (Short K n) := Sparse.Step.snd.left
  obtain ⟨eq,le⟩ := selectRun_spec p () L
  change Menu L (selectRun p () L).value ∧ _
  rw [eq]
  refine ⟨menu (choose_correct (by simp) encode L),le.trans ?_⟩
  have : p.size ≤ 10 := by
    simp only [p,Step.size,Step.left,Step.via,Step.fst,Step.snd,Step.atom,Core.size]
    decide
  gcongr
  omega

end FastLDMI.Blocking.Word
