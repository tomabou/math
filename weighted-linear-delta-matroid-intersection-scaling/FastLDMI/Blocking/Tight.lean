import FastLDMI.Blocking.Balance

/-!
Equation B2 and its equality conditions, with all dual labels doubled as
in the frozen table. The criterion applies to every nonzero matching
term; it does not assume that a nonzero term survives cancellation.
-/

namespace FastLDMI.Blocking
open LDMI Finset HI

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
  {F : Frozen T I R K} {d : ℕ} {t : Finset T} {s : Finset I} {m : V T I R → V T I R}

def gradeContact (F : Frozen T I R K) (d : ℕ) (x y : V T I R) : Prop :=
  F.level d x + F.level d y = 2 * F.joint d x y

theorem gradeContact_comm (F : Frozen T I R K) (d : ℕ) (x y : V T I R) :
    gradeContact F d x y ↔ gradeContact F d y x := by
  simp [gradeContact,Frozen.joint,Frozen.overlap,and_comm,add_comm]

theorem slack_eq (F : Frozen T I R K) (d : ℕ) (m : V T I R → V T I R) (x : V T I R) :
    slack F.cuts F.p m x =
      F.level d x + F.level d (m x) - 2 * F.joint d x (m x) := by
  rw [slack,F.distance d,Frozen.level,Frozen.level]
  ring

variable [Field K] [Fintype T] [Fintype I] [Fintype R]
variable {M : Mat (Axes T I) K}

structure Saturated (F : Frozen T I R K) (d : ℕ) (t : Finset T) (s : Finset I)
    (m : V T I R → V T I R) : Prop
    extends Match (Edge F.A) (slots t s F.used) m where
  tight : ∀ i ∈ slots t s F.used, gradeContact F d i (m i)
  once : ∀ e ∈ F.cuts, (ports (slots t s F.used ∩ e.1) m).card = 1

theorem B2 (v : F.Valid M d) (h : Paired m (slots t s F.used)) :
    2 * (2 * (s.card:ℤ) - t.card * (d:ℤ)) =
    (∑ i ∈ slots t s F.used, (F.level d i + F.level d (m i) - 2 * F.joint d i (m i))) +
      2 * (amount F.cuts (slots t s F.used) m - CutList.tax F.cuts (slots t s F.used)) := by
  have e := balance h F.cuts F.p
  rw [v.dual.balance] at e
  simp only [slack_eq F d] at e
  omega

theorem saturation_iff (v : F.Valid M d) (h : Match (Edge F.A) (slots t s F.used) m) :
    t.card*d = 2*s.card ↔ Saturated F d t s m := by
  have e := equality h.toPaired F.cuts F.p v.positive (fun i hi => v.dual.lower _ _ (h.edge hi))
  rw [v.dual.balance] at e
  have eq : t.card*d = 2*s.card ↔
      CutList.tax F.cuts (slots t s F.used) + 2 * s.card - (t.card:ℤ) * d =
        CutList.tax F.cuts (slots t s F.used) := by
    rw [show t.card*d = 2*s.card ↔ (t.card:ℤ)*d = 2*(s.card:ℤ) by norm_cast]
    omega
  rw [eq,e]
  constructor
  · rintro ⟨edges,cuts⟩
    refine ⟨h,?_,?_⟩
    · intro i hi
      have u := edges i hi
      rw [slack_eq F d,sub_eq_zero] at u
      exact u
    · intro a ha
      exact (cuts a ha).trans ((v.dual.proper a ha).odd t s)
  · intro g
    constructor
    · intro i hi
      rw [slack_eq F d,sub_eq_zero]
      exact g.tight i hi
    · intro a ha
      exact (g.once a ha).trans ((v.dual.proper a ha).odd t s).symm

theorem saturated_exists (v : F.Valid M d) (reg : Reg M (axes t s))
    (short : t.card*d = 2*s.card) : ∃ m, Saturated F d t s m := by
  obtain ⟨m,h⟩ := ((v.same.reg t s).mpr reg).matching v.same.alt
  exact ⟨m,(saturation_iff v h).mp short⟩

end FastLDMI.Blocking
