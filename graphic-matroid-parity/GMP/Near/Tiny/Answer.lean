import GMP.Near.Tiny.Corrector

/-!
# Correctness and charging of a single numerical mask
-/

namespace GMP.Near.Tiny

open GMP.Near.Micro GMP.Cost GMP.Queries.Digit

variable {x : Slots} {k l a P : ℕ} {y : Bins.Feed} {z : Bins.Depot}
    {U : Short.Menu} {E : Type} {S : Bins.Snapshot E} {g : Bins.Gate E} {e : E}

structure Answers (k : ℕ) (x : Slots) (U : Short.Menu) (l m : ℕ) : Prop where
  small : m < bitmap x.1.1
  value : 0 < extent x → ∀ a < cells x.1.1,
    field 2 m a = 1 ↔ U.positive l (firstName x) (synthetic k x a)

theorem Known.call (h : Known k y z x) (test : U.Tests (Bins.file z) S g P)
    (valid : S.valid e) (hl : l < U.copies) (pos : 0 < extent x) (a : ℕ) :
    let r := g.call (e,queryCell k x l a)
    (r.1 = true ↔ U.positive l (firstName x) (synthetic k x a)) ∧ r.2 ≤ P := by
  obtain ⟨lt,eq⟩ := Short.occurrence h.chart.stock h.owner
    (pos.trans_le (h.chart.limit h.owner))
  have b := test e valid _ lt _ hl (synthetic k x a)
  dsimp only at b
  rw [eq] at b
  simp only [queryCell,firstName,h.chart.label h.owner pos]
  exact b

theorem count_le (x : Slots) : count x ≤ cells x.1.1 := by unfold count; split <;> omega

theorem count_pos (h : a < count x) : 0 < extent x := by
  unfold count at h
  split at h <;> omega

theorem corrector_spec (k : ℕ) (g : Bins.Gate E) : ∃ C, ∀ y z x U S P e l,
    Known k y z x → Short.Menu.Tests U (Bins.file z) S g P →
    S.valid e → l < U.copies →
    let r := corrector k g ((e,x),l)
    Answers k x U l r.1 ∧ r.2 ≤ C+cells x.1.1*(P+C) := by
  obtain ⟨Q,b⟩ := (queryFormula k E).bounded
  obtain ⟨D,price⟩ := bits_spec (countFormula E) (ask k g)
  refine ⟨D+Q+1,?_⟩
  intro y z x U S P e l h test valid hl
  let Y := fun a => U.positive l (firstName x) (synthetic k x a)
  have read (i) (hi : i < count x) :
      ((ask k g (((e,x),l),i)).1 = true ↔ Y i) ∧
        (ask k g (((e,x),l),i)).2 ≤ P+Q+1 := by
    obtain ⟨eq,bound⟩ := h.call test valid hl (count_pos hi) i
    have := b (((e,x),l),i)
    simp only [ask,Cost.bind,(queryFormula k E).value]
    exact ⟨eq,by omega⟩
  obtain ⟨data,time⟩ := price ((e,x),l) _ _ read
  refine ⟨⟨data.width.trans_le (Nat.pow_le_pow_right (by decide) (count_le x)),?_⟩,
    time.trans (Nat.add_le_add (by omega) (Nat.mul_le_mul (count_le x) (by omega)))⟩
  intro pos i hi
  exact data.bit i (by simp only [count,pos,ite_true,hi])

end GMP.Near.Tiny
