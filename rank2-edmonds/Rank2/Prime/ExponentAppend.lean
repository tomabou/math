import Rank2.Prime.ExponentVector

/-! The reporting program preserves the full primal certificate and appends one
integer in {0,1,2} per label. Both time and height refer to this combined program. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Exponent
open Pencil Code Run Polynomial

variable {n p m k r b w : ℕ} {K : Type} [Field K] [DecidableEq K]
    {a : Data n p m K} {g : Gauge K} {y : Primal.Report n p m} {s t : Support m}
    {q : Solver (side n m) (side p m) m} {u : Primal.Proc n p m k}
    {h b₁ b₂ w₁ w₂ : ℕ}
    {P Q : ℕ[X]} {f : Decode n p m}

abbrev Report (n p m k : ℕ) := Both (Primal.Solution n p m k) (Vector m)

abbrev Program (n p m k : ℕ) := Code (Data n p m) (Report n p m k)

def append (u : Primal.Proc n p m k) (f : Decode n p m) : Program n p m k :=
  .keep u (.pair .snd (.seq (.pair .fst (.seq .snd .fst)) f))

def Valid (a : Data n p m K) (v : Report n p m k K) : Prop :=
  Primal.Valid a v.1 ∧ Exact a v.1.1 v.2

theorem append_ok {g : K → ℕ}
    {v : Primal.Solution n p m k K}
    (hv : Primal.Valid a v) (hu : Meets (u.run g a) v w₁ b₁)
    (hf : Finishes a v.1 (f.run g (a,v.1)) w₂ b₂) :
    Valid a ((append u f).run g a).val ∧
    ((append u f).run g a).work ≤ w₁+w₂ ∧
    ((append u f).run g a).peak ≤ b₁+b₂ := by
  obtain ⟨d,hd,hf⟩ := hf
  have ht : Meets
      ((Code.snd : Code (Both (Data n p m) (Primal.Solution n p m k)) _).run g (a,v))
      v 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hs : Meets
      ((Code.pair .fst (.seq .snd .fst) :
        Code (Both (Data n p m) (Primal.Solution n p m k)) (Source n p m)).run g (a,v))
      (a,v.1) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h := Code.keep_meets hu (Code.pair_meets ht (Code.seq_meets hs hf))
  refine ⟨?_,h.2.1.trans (by omega),h.2.2.trans (by omega)⟩
  rw [append,h.1]
  exact ⟨hv,hd⟩

def Works (q : Program n p m k) (w : ℕ) (P : ℕ[X]) : Prop :=
  (∀ (K : Type) [Field K] [DecidableEq K] (a : Data n p m K),
    let R := q.run (fun _ => 0) a
    Valid a R.val ∧ R.work ≤ w) ∧
  (∀ a : Data n p m ℚ, let R := q.run bits a
    Valid a R.val ∧ R.work ≤ w ∧ R.peak ≤ P.eval (inputLength a))

theorem append_works (hu : Primal.Works u w₁ P)
    (hf : Correct f w₂ Q) : Works (append u f) (w₁+w₂) (P+Q) := by
  constructor
  · intro K _ _ a
    obtain ⟨hv,hw⟩ := hu.1 K a
    obtain ⟨b,hb⟩ := hf.1 K hv.1
    have h := append_ok (u := u) (f := f) (g := fun _ => 0) hv
      (show Meets _ _ w₁ (u.run (fun _ => 0) a).peak from ⟨rfl,hw,le_rfl⟩) hb
    exact ⟨h.1,h.2.1⟩
  · intro a
    obtain ⟨hv,hw,hb⟩ := hu.2 a
    simp only [eval_add]
    exact append_ok (u := u) (f := f) (g := bits) hv
      ⟨rfl,hw,hb⟩ (hf.2 hv.1)

end Rank2.Exponent

