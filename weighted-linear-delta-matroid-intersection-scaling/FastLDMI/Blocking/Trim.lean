import FastLDMI.Blocking.Tight
import FastLDMI.Blocking.Partition

/-! On a shortest support the operation of setting nontight entries to
zero preserves the entire Pfaffian, including its sign. -/

namespace FastLDMI.Blocking
open LDMI Pf HI Finset
noncomputable section
open scoped Classical

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
  {F : Frozen T I R K} {d : ℕ} {t : Finset T} {s : Finset I} {m : V T I R → V T I R}

def tightGate (F : Frozen T I R K) (d : ℕ) : Gates Unit (V T I R) where
  keep _ := gradeContact F d
  symm _ := gradeContact_comm F d

variable [Field K]

def tightTable (F : Frozen T I R K) (d : ℕ) : Mat (V T I R) K :=
  (tightGate F d).restrict F.A ()

theorem tight_edge {x y : V T I R} :
    Edge (tightTable F d) x y ↔ Edge F.A x y ∧ gradeContact F d x y := by
  by_cases h : gradeContact F d x y <;> simp [tightTable,tightGate,Gates.restrict,Edge,h]

variable [Fintype T] [Fintype I] [Fintype R] {M : Mat (Axes T I) K}

theorem tight_alt (v : F.Valid M d) : Alt (tightTable F d) :=
  (tightGate F d).alt v.same.alt ()

theorem tight_pf (v : F.Valid M d) (short : t.card*d = 2*s.card) :
    pf F.A (slots t s F.used) = pf (tightTable F d) (slots t s F.used) := by
  have u : (tightGate F d).Partitions F.A (slots t s F.used) ({()} : Finset Unit) := by
    intro m h
    have e : (tightGate F d).admits () (slots t s F.used) m :=
      ((saturation_iff v h).mp short).tight
    simp [e]
  simpa [tightTable] using (tightGate F d).partition v.same.alt u

theorem tight_reg (v : F.Valid M d) (short : t.card*d = 2*s.card) :
    Reg M (axes t s) ↔ Reg (tightTable F d) (slots t s F.used) := by
  rw [← v.same.reg,regular_iff v.same.alt,regular_iff (tight_alt v),tight_pf v short]

theorem tight_saturated (v : F.Valid M d) (short : t.card*d = 2*s.card)
    (h : Match (Edge (tightTable F d)) (slots t s F.used) m) :
    Saturated F d t s m :=
  (saturation_iff v (h.mono fun _ _ _ _ e => (tight_edge.mp e).1)).mp short

end
end FastLDMI.Blocking
