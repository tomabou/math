import Rank2.SymbolRun.Inspect

/-! Existence of a tree of bounded depth in the explicit coordinate
system. This translation is used only to prove the search terminates. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Synth
open Audit Pencil

variable {n p m d w b : ℕ} {K : Type} [Field K] [DecidableEq K] {full : Bool}

def frame (n p m : ℕ) : Data n p m (Fin (size n p m)) :=
  (fun i j => coords n p m (.inl (i,j)),
   fun k i s => coords n p m (.inr (.inl (k,i,s))),
   fun k s j => coords n p m (.inr (.inr (k,s,j))))

def project (q : Solver n p m) : Candidate n p m :=
  (compile q _ (frame n p m)).bind fun _ _ y => .ret (encode n p y)

def sample (q : Solver n p m) (w : ℕ) : Candidate n p m :=
  (project q).cut (fun _ => (0,fun _ => false)) w

theorem sample_depth (q : Solver n p m) (w : ℕ) : (sample q w).depth ≤ w :=
  Tree.cut_depth _ _ _

theorem project_ok (h : K → ℕ) (q : Solver n p m) (x : ℕ → K) :
    Tree.Valid h (project q) (dataRegs n p m x)
      ((q.run h (table n p m x)).bind fun y => Run.pure (encode n p y)) := by
  have hu := compile_sound q h _ (dataRegs n p m x) (frame n p m)
  apply hu.bind
  intro k e y z he hz
  change z = _ at hz
  rw [hz]
  exact Tree.Valid.ret rfl

/-- Simultaneous total correctness for every field, with a height
estimate whenever the input entries have height at most one. -/
def Compatible (full : Bool) (t : Candidate n p m) (b : ℕ) :=
  ∀ (K : Type) [Field K] [DecidableEq K] (x : ℕ → K) (g : Gauge K),
    InputBound g 1 (table n p m x) →
    let r := t.run (height g) (dataRegs n p m x)
    (post n p m full r.val).holds x ∧ r.peak ≤ b

theorem sample_ok {q : Solver n p m}
    (hr : ∀ (K : Type) [Field K] [DecidableEq K] (a : Data n p m K) (g : Gauge K),
      InputBound g 1 a →
      let R := q.run (height g) a
      R.val.1 = Pencil.rank a (Support.all m) ∧ R.work ≤ w ∧ R.peak ≤ b ∧
        (full = true → Optimal a R.val.2 ∧ Witness a R.val.1 R.val.2 ∧ Pencil.First a R.val.2)) :
    Compatible full (sample q w) b := by
  intro K _ _ x g h
  obtain ⟨he,hw,hb,hs⟩ := hr K _ g h
  have ht := project_ok (height g) q x
  simp only [Tree.Valid,Within,Run.bind_work,Run.bind_val,Run.bind_peak,
    Run.pure,Nat.add_zero,max_eq_left (Nat.zero_le _)] at ht
  have hl : (q.run (height g) (table n p m x)).val.1 ≤ min n p := by
    rw [he,Pencil.rank,fracRank]
    exact le_min ((Matrix.rank_le_card_height _).trans (by simp))
      ((Matrix.rank_le_card_width _).trans (by simp))
  dsimp only
  rw [sample,Tree.run_cut _ _ _ _ _ (ht.2.1.trans hw),ht.1,post_iff]
  simp only [encode,min_eq_left hl]
  exact ⟨⟨he,hs⟩, ht.2.2.trans hb⟩

end Rank2.Synth
