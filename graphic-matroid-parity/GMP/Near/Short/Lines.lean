import GMP.Near.Short.Picker

/-!
# Exactness of the rectangular cut table
-/

namespace GMP.Near.Short

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode GMP.Near.Bins GMP.Near.Fixed

variable {E : Type} {p : Picker E} {S : Snapshot E} {m : Matrix} {z : Depot}
    {s : File} {K C u j i : ℕ} {e : E}

def Observes (p : Picker E) (S : Snapshot E) (m : Matrix) (s : File) (K C : ℕ) :=
  ∀ e, S.valid e → ∀ i < entries s, ∀ j < K,
    let a := p.call (e,Bins.row s i,j)
    a.1 = m (Bins.row s i) j ∧ a.1.1 < 4 ∧ a.2 ≤ C

def line (z : Depot) (m : Matrix) (u j : ℕ) :=
  if 0 < number z.1.2 u then m (representative z u) j else (0,0)

structure Supplied (z : Depot) (m : Matrix) (K : ℕ) (c : Cuts) : Prop where
  width : c.size = K
  entry : ∀ u < owners (file z), ∀ j < K, cut c u j = line z m u j
  blank : ∀ u, owners (file z) ≤ u → ∀ j < K, cut c u j = (0,0)
  correct : Bins.Correct (z,c)

theorem sample_spec (h : Stock z) (hu : u < owners (file z)) (pos : 0 < number z.1.2 u) :
    sample z u < Bins.length z ∧ owner (file z) (sample z u) = u :=
  h.ready.entry (by decide : 0 < 4) hu le_rfl (Nat.lt_of_sub_pos pos)

theorem nonempty (h : Stock z) (hi : i < Bins.length z) :
    0 < number z.1.2 (owner (file z) i) := by
  obtain ⟨lo,lt⟩ := h.ready.inside (by decide : 0 < 4) hi
  exact Nat.sub_pos_of_lt (lo.trans_lt lt)

theorem readSlot_spec (p : Picker E) :
    ∃ D, ∀ S m z K C e, Stock z → Observes p S m (file z) K C → S.valid e →
    ∀ i < owners (file z)*K,
      let y := readSlot p (((z,K),e),i)
      y.1 = line z m (i/K) (i%K) ∧ y.1.1 < 4 ∧ y.2 ≤ D+C := by
  obtain ⟨F,b⟩ := (slotFormula E).bounded
  refine ⟨F+2,?_⟩
  intro S m z K C e ok reads valid i hi
  have pos : 0 < K := Nat.pos_of_ne_zero fun eq => by
    rw [eq,Nat.mul_zero] at hi; omega
  have hu := (Nat.div_lt_iff_lt_mul pos).mpr hi
  have := b (((z,K),e),i)
  simp only [readSlot,Cost.bind,(slotFormula E).value,atSlot,Cost.branch,ret,
    decide_eq_true_eq,line]
  by_cases h : 0 < number z.1.2 (i/K)
  · simp only [ite_eq_left h]
    obtain ⟨eq,lt,time⟩ := reads _ valid _ (sample_spec ok hu h).1 _ (Nat.mod_lt i pos)
    refine ⟨eq,lt,?_⟩
    unfold representative
    omega
  simp only [ite_eq_right h]
  exact ⟨trivial,by decide,by omega⟩

end GMP.Near.Short
