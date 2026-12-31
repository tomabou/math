import Rank2.BaseChange
import Rank2.Recovery

/-! Reduction from a full rank algorithm and a difference-at-most-two
algorithm to a support algorithm. The second algorithm may reuse state. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Recovery
open Pencil Run
attribute [local irreducible] Pencil.rank

variable {K L : Type} [Field K] [Field L] {n p m : ℕ} {Z : Wire}
    (f : K →+* L) (a : Data n p m K) (point : Z K → Fin m → L) (bounded : Z K → Prop)

def Attains : Valid m Z K :=
  fun s z => bounded z ∧ numeric (extend f a) s (point z) = rank a s

variable [DecidableEq K] (h : K → ℕ)

def SmallGap (t : Trial n p m Z) (w b : ℕ) : Prop :=
  ∀ (s : Support m) (z : Z K), bounded z →
    rank a s ≤ numeric (extend f a) s (point z) + 2 →
    ∃ z' : Z K, Meets (t.run h (a,s,z)) (rank a s,z') w b ∧
      Attains f a point bounded s z'

variable {f a point bounded h} {q : Initial n p m Z} {t : Trial n p m Z} {w w' b : ℕ}

theorem smallGap_tries (ht : SmallGap f a point bounded h t w' b) :
    Tries a h (Attains f a point bounded) t w' b := by
  rintro s z _ ⟨hb, he⟩ i
  apply ht _ _ hb
  have hu := update_one (extend f a) s i (point z)
  exact (rank_mono a (Support.drop_le s i)).trans (he.ge.trans hu)

def maskPoint (s : Support m) (x : Fin m → L) : Fin m → L :=
  fun i => if s i then x i else 0

omit [DecidableEq K] in
theorem maskPoint_eq (s : Support m) (x : Fin m → L) :
    atPoint (extend f a) (Support.all m) (maskPoint s x) = atPoint (extend f a) s x := by
  ext l j
  simp only [atPoint, Matrix.of_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  cases hi : s i <;> simp [Support.all, maskPoint, hi]

theorem solve_gap
    (hs : Starts a h (Attains f a point bounded) q w b)
    (ht : SmallGap f a point bounded h t w' b) :
    ∃ (s : Support m) (z : Z K),
      Meets ((solve q t).run h a) (rank a (Support.all m),s,z) (overhead m w w') b ∧
      bounded z ∧ Optimal a s ∧ Witness a (rank a (Support.all m)) s ∧
      numeric (extend f a) (Support.all m) (maskPoint s (point z)) = rank a (Support.all m) ∧
      ∀ i, maskPoint s (point z) i ≠ 0 ↔ s i = true := by
  obtain ⟨s,z,hr,⟨hb,hn⟩,ho,hw⟩ := solve_meets hs (smallGap_tries ht)
  refine ⟨s,z,hr,hb,ho,hw, ?_, ?_⟩
  · unfold numeric
    rw [maskPoint_eq]
    exact hn.trans ho.1
  · intro i
    by_cases hi : s i = true
    · simp [maskPoint, hi, ho.nonzero f _ hn i hi]
    · simp [maskPoint, hi]

end Rank2.Recovery
