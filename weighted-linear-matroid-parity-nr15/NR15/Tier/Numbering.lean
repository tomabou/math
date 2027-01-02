import NR15.Tier.Layout

/-! Relating compact slots to original pair numbers and their support metric. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Builder.Layout
open NR53 NR15.Tier.Stream Compare Finset
variable {F : Type} [Field F] {y : Layout F} {S : Fin y.n → Labels y.x}

structure Numbering (y : Layout F) (S : Fin y.n → Labels y.x) (u : Mem Bool) : Prop where
  pos : 0 < limit y.x
  indexed : Indexed u (limit y.x) y.w
  cover : ∀ i, S i ⊆ ids (even y.x).pairs u
  read : ∀ i, ∀ j : P y.x, y.V i.val j.val = Incidence.bits (S i) j

namespace Numbering
variable {u : Mem Bool} (h : Numbering y S u)
include h

theorem card : (ids (even y.x).pairs u).card = y.d := (slot_card h.indexed).symm

theorem low {k : ℕ} (r : k < y.d) :
    y.orig k < limit y.x ∧ u (y.orig k) = true ∧ y.pos (y.orig k) = k := by
  obtain ⟨a,b,c⟩ := h.indexed.lower k r
  simp only [orig,Layout.pos,ite_eq_left r,ite_eq_left a]
  exact ⟨a,b,c⟩

theorem high {k : ℕ} (r : k < limit y.x) (q : u k = true) :
    y.pos k < y.d ∧ y.orig (y.pos k) = k := by
  obtain ⟨a,b⟩ := h.indexed.upper k r q
  change y.w.2.2 k < y.d at a
  simp only [Layout.pos,orig,ite_eq_left r,ite_eq_left a]
  exact ⟨a,b⟩

theorem part {i : Fin y.n} {k : P y.x} (r : k ∈ S i) :
    y.pos k.val < y.d ∧ y.orig (y.pos k.val) = k.val :=
  h.high k.isLt ((mem_ids _ _).mp (h.cover i r))

theorem between {k : ℕ} (r : k ≤ y.d) :
    y.orig k ≤ limit y.x ∧ y.pos (y.orig k) = k := by
  rcases r.eq_or_lt with e|p
  · simp [e,orig,Layout.pos]
  · exact ⟨(h.low p).1.le,(h.low p).2.2⟩

theorem from_code {j : ℕ} (r : j < 2*(y.d+1)) :
    y.encode (y.decode j) = j := by
  have w := h.between (show j/2 ≤ y.d by omega)
  have g : (2*y.orig (j/2) + j%2)/2 = y.orig (j/2) := by omega
  rw [encode,decode,g,w.2]
  omega

theorem cols {i : Fin y.n} (j : Option (P y.x))
    (r : j ∈ (trialPad y.x).lift (S i)) :
    let k := j.elim (limit y.x) Fin.val
    y.pos k ≤ y.d ∧ y.orig (y.pos k) = k ∧ y.keep i.val (y.pos k) = true := by
  cases j with
  | none =>
    have w := (trial_none _).mp r
    simp [Layout.pos,orig,keep,w]
  | some j =>
    have v := (trial_some _ _).mp r
    obtain ⟨a,c⟩ := h.part v
    have g : y.w.2.1 (y.pos j.val) = j.val := by simpa only [orig,ite_eq_left a] using c
    exact ⟨a.le,c,by simp [keep,a,g,h.read,Incidence.bits,v]⟩

theorem to_pair {i : Fin y.n} {k : ℕ} (a : k ≤ y.d) (r : y.keep i.val k = true) :
    ∃ j ∈ (trialPad y.x).lift (S i), j.elim (limit y.x) Fin.val = y.orig k := by
  rcases a.eq_or_lt with e|z
  · refine ⟨none,(trial_none _).mpr ?_,by simp [e,orig]⟩
    simpa [keep,e] using r
  · let j : P y.x := ⟨y.orig k,(h.low z).1⟩
    have t : y.V i.val j.val = true := by
      simpa only [j,orig,keep,ite_eq_left z] using r
    rw [h.read,Incidence.bits,decide_eq_true_eq] at t
    exact ⟨some j,(trial_some _ _).mpr t,rfl⟩

theorem words : Words y.wordData y.b S (ids (even y.x).pairs u) := by
  let e (k : ℕ) : P y.x :=
    if a : k < y.d then ⟨y.orig k,(h.low a).1⟩ else ⟨0,h.pos⟩
  have eq (k : ℕ) (a : k < y.d) : (e k).val = y.orig k := by simp [e,a]
  apply Words.of_map _ _ _ _ e
  · rw [h.card]
    exact y.square
  · intro k r
    rw [h.card] at r
    rw [mem_ids,eq k r]
    exact (h.low r).2.1
  · intro j r
    obtain ⟨a,c⟩ := h.high j.isLt ((mem_ids _ _).mp r)
    rw [h.card]
    exact ⟨_,a,Fin.ext ((eq _ a).trans c)⟩
  · intro k r l t g
    rw [h.card] at r t
    have d : y.orig k = y.orig l := (eq _ r).symm.trans ((congrArg Fin.val g).trans (eq _ t))
    exact (h.low r).2.2.symm.trans ((congrArg y.pos d).trans (h.low t).2.2)
  · intro i k r
    rw [h.card] at r
    rw [y.word_eq i.isLt (r.trans_le y.square),← h.read,eq _ r]
    simp [bit,orig,r]
  · intro i k r t
    rw [h.card] at r
    rw [y.word_eq i.isLt t]
    simp [bit,not_lt.mpr r]

end Numbering
end NR15.Tier.Builder.Layout
