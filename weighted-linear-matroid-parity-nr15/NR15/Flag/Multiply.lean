import NR15.Flag.Band
import NR15.Flag.Interval

/-! An actual variable-size LF8 call. The code receives the correction
records and source rows only. It builds sparse lists, builds transposed
masks only in the wide branch, and chooses the window size itself. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Assembly
open NR53 Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {n c p i j : ℕ} {x : Task F}

theorem active_le (v : i < rows x.1) :
    #(Windows.group (rank x.1) (fun k => support (saved x.1) k i)) ≤
      #(hits (x.1.2.1 i) (stages x.1)) := by
  let z := x.1.2.1 i
  refine (card_le_card (t := (hits z (stages x.1)).image (fun t => (z t).2.1)) ?_).trans
    card_image_le
  intro k hk
  obtain ⟨m,g⟩ := Windows.mem_group.mp hk
  obtain ⟨t,ht,e,b⟩ := (support_in m v).mp g
  exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_range.mpr ht,e⟩,b⟩

theorem Plan.interval (a : Plan x n c p) (b : ¬ narrow x) :
    Interval.Conditions (batch x) n (scale x) (level x) c p := by
  refine ⟨⟨?_,?_⟩,a.large b,rfl,a.sources,a.xLe,a.yLe,?_⟩
  · intro i hi j hj u
    change i < rows x.1 at hi
    change j < rank x.1 at hj
    change left (saved x.1) i j ≠ 0 at u
    rw [left_in hi] at u
    apply (support_in hj hi).mpr
    exact (selected ..).mp ((legal_build (a.legal _ hi)).support _ u)
  · intro k hk i hi j hj l hl s t e d
    change k < rank x.1 at hk
    change i < rows x.1 at hi
    change j < rows x.1 at hj
    change l < rows x.1 at hl
    exact (support_in hk hl).mpr (a.ranges k hk i hi j hj l hl
      ((support_in hk hi).mp s) ((support_in hk hj).mp t) e d)
  · intro i hi
    change i < rows x.1 at hi
    exact (Nat.mul_le_mul_left _ (active_le hi)).trans (a.overlap i hi)

def run (x : Task F) :=
  if narrow x then direct x.1 else Interval.run (batch x)

theorem Plan.correct (a : Plan x n c p) (hi : i < rows x.1) (hj : j < cols x.1) :
    run x i j = applies x.1 i j := by
  unfold run
  split
  · exact a.legal.direct hi hj
  next b =>
    have w := a.interval b
    exact (Interval.correct w.sized w.toSupported hi hj).trans (a.legal.dot hi)

theorem paid_run (h : 0 < δ) (x : I → Task F) (n c p : I → ℕ)
    (a : ∀ i, Plan (x i) (n i) (c i) (p i)) :
    Paid F x (fun i => run (x i)) (fun i => fee δ (x i) (n i) (c i) (p i)) := by
  let T := fun i => fee δ (x i) (n i) (c i) (p i)
  have t : Budget T := fun i => (a i).budget δ
  apply Paid.test (p:=fun i => narrow (x i)) t (fixed_narrow.paid x t)
  · let U := {i // narrow (x i)}
    have z := paid_direct (fun i : U => (x i).1) (fun i => upper (x i) (c i) (p i))
      (fun i => (a i).yPos) (fun i => (a i).xPos) (fun i => (a i).light)
    have s := z.mono (U:=fun i : U => T i) (fun i => (a i).short h.le i.property)
    exact (Paid.input.fst.seq s).congr (fun i => (ite_eq_left i.property).symm)
  · let U := {i // ¬ narrow (x i)}
    have z := paid_batch (fun i : U => x i) (fun i => n i) (fun i => c i) (fun i => p i)
      (fun i => a i) h.le (fun i => i.property)
    have q := Interval.paid_bound h (fun i : U => batch (x i))
      (fun i => n i) (fun i => scale (x i)) (fun i => level (x i))
      (fun i => c i) (fun i => p i) (fun i => (a i).interval i.property)
    have s := q.mono (U:=fun i : U => T i) (fun i =>
      le_add_of_nonneg_left (by unfold setup; positivity))
    exact (z.seq s).congr (fun i => (ite_eq_right i.property).symm)

end NR15.Flag.Assembly
