import Rank2.Forest.GridPeak
import Rank2.Forest.GridCharge
import Rank2.Forest.PrimalPost

/-! Combining a working-field rank algorithm and the sweep. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Triple
open Matrix Pencil Transfer Run Code Polynomial Assembly

abbrev Bonus (n p m : ℕ) := Code (Both (Query n p m) (Primal.Tuple n p m)) (Response n p m)
abbrev Ask (d n p m : ℕ) := Both (Point d) (Query n p m)
abbrev Worker (d n p m : ℕ) := Code (Ask d n p m) (Response n p m)

variable {n p m d w v : ℕ} {full : Bool}
    {P : Primal.Worker d n p m} {q : Bonus n p m} {H : ℕ → ℕ} {J : ℕ[X]}

def Adds (full : Bool) (q : Bonus n p m) (w : ℕ) (P : ℕ[X]) : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (b : ℕ)
    (a : Data n p m K) (α : K) (y : Primal.Report n p m) (x : Fin m → K),
    InputBound g b a → Third α → height g α ≤ b →
    Stage.Bounded g b x → Primal.Realization full a y x →
    ∃ z, Run.Meets (q.run (height g) ((a,α),y,x)) z w (P.eval (n+p+m+b)) ∧ Valid full a α z

def After (full : Bool) (ε : ℝ) : Prop :=
  ∃ (D : ℝ) (P : ℕ[X]), 0 < D ∧ ∀ (n p m : ℕ),
    ∃ (q : Bonus n p m) (w : ℕ), Adds full q w P ∧
      (w:ℝ) ≤ D*((extent n p m:ℝ)^(9/4+ε) + (width m:ℝ)^(exponent full ε))

def Does (full : Bool) (q : Worker d n p m) (w : ℕ) (F : ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (b : ℕ)
    (z : Fin d → K) (a : Data n p m K) (α : K), Stage.Alphabet g b z →
      InputBound g b a → Third α → height g α ≤ b →
    ∃ y, Meets (q.run (height g) (z,a,α)) y w (F b) ∧ Valid full a α y

def join (P : Primal.Worker d n p m) (q : Bonus n p m) : Worker d n p m :=
  (.pair .snd (.seq (.pair .fst (.seq .snd .fst)) P) : Code (Ask d n p m) _).seq q

theorem append (hP : Primal.Strong (Primal.law full) P w H) (hq : Adds full q v J) :
    Does full (join P q) (w+v) (Primal.postH H J n p m) := by
  intro K _ _ g b z a α hz ha hα hc
  obtain ⟨y,x,hw,hs,hx⟩ := hP K g b z a hz ha
  have hr : Meets ((.snd : Code (Ask d n p m) _).run (height g) (z,a,α)) (a,α) 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hp : Meets ((.pair .fst (.seq .snd .fst) : Code (Ask d n p m) (Primal.Ask d n p m)).run
      (height g) (z,a,α)) (z,a) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have ha' : InputBound g (b+H b) a :=
    ⟨ha.1.mono (by omega),ha.2.1.mono (by omega),ha.2.2.mono (by omega)⟩
  obtain ⟨u,ht,hu⟩ := hq K g _ a α y x ha' hα (by omega) (hx.mono (Nat.le_add_left ..)) hs
  exact ⟨u,(seq_meets (pair_meets hr (seq_meets hp hw)) ht).weaken (by omega)
    (by unfold Primal.postH;omega),hu⟩

def session (n p m : ℕ) : Code (Both (Query n p m) (Primal.Tuple n p m)) (Session n p m) :=
  .pair (.pair (.seq .fst .fst) (.pair (.seq .snd (.seq .fst (.seq .snd .fst)))
    (.seq .snd .snd))) (.seq .fst .snd)

theorem after (full : Bool) {δ : ℝ} (hδ : 0 < δ) : After full δ := by
  obtain ⟨C,G,A,hA,he⟩ := engines (by linarith) (MM.square hδ)
  obtain ⟨J,hJ⟩ := polyCost C G
  have hC : 0 < sweepC A (9/4+δ) := by unfold sweepC; positivity
  refine ⟨36*A+sweepC A (9/4+δ),J,by positivity,fun n p m => ?_⟩
  obtain ⟨w,q,hw⟩ := he (extent n p m) (by unfold extent;omega)
  obtain ⟨t,u,ht⟩ := he (width m) (by unfold width;omega)
  obtain ⟨k,s,hk⟩ := he (side m) (by unfold side;omega)
  refine ⟨(session n p m).seq (convert q u s n p m),conversionW m w t k,?_,?_⟩
  · intro K _ _ g b a α y x ha hα hc hx hy
    have ha' : InputBound g (b+2) a :=
      ⟨ha.1.mono (by omega),ha.2.1.mono (by omega),ha.2.2.mono (by omega)⟩
    obtain ⟨z,hr,hz⟩ := convert_ok q u s (y := y) (by simp [extent];omega)
      (by simp [extent];omega) (by simp [extent];omega)
      (by simp [width];omega) le_rfl ha' (hx.mono (by omega)) (by omega) (by omega) hα hy
    have hv : Meets ((session n p m).run (height g) ((a,α),y,x)) ((a,y.2.1,x),α) 0 0 :=
      ⟨rfl,le_rfl,le_rfl⟩
    exact ⟨z,(seq_meets hv hr).weaken (by omega) (by rw [Nat.zero_max];exact hJ n p m b),hz⟩
  · unfold conversionW
    push_cast
    have hs := sweep_budget full hδ hA ht hk
    have h₁ := mul_nonneg hC.le (show 0 ≤ (extent n p m:ℝ)^(9/4+δ) by positivity)
    have h₂ := mul_nonneg hA.le (show 0 ≤ (width m:ℝ)^(exponent full δ) by positivity)
    linarith only [hw,hs,h₁,h₂]

end Rank2.Triple
