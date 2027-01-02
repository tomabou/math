import NR15.Tier.StudyReadyCost
/-! A complete long walk at the usual per-digit area and depth.
Its horizon no longer enters the time bound. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Phys NR53.Skew NR53.Front Finset Classical
open NR53.Branched NR15.Digit NR53.Phase NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {T : I → Stage F} {X : I → Digit.Frame F} {σ δ : ℝ} {k d : ℕ}

structure Produced (t : Stage F) (x : Digit.Frame F) (a : Mem F)
    (y : Cabinet F × Grid F) : Prop where
  same : y.1 = thin (arrival t x a)
  stored : ∀ v, Window.Stored (Branched.close (arrival t x a) v) y.2
  lit : litData (Window.expose y) = litData (arrival t x a).1.1

theorem motion_rate (t : Stage F) (h : 3/2 ≤ σ) (e : σ = 3/2 + δ) (m : 6 ≤ k) :
    Timeline.Track.Wide.price δ 6 (high t) (volume t) ≤
      ↑(Digit.scale σ 72000 6)*t.bill σ k := by
  have q := high_bound t
  have a := Digit.rate_le 6 (show 0 ≤ σ by linarith) q.2.1 q.2.2
  refine le_trans ?_ (a.trans (mul_le_mul_of_nonneg_left
    (Digit.rate_mono t.pos le_rfl m) (by positivity)))
  unfold Timeline.Track.Wide.price Digit.rate
  rw [← e,mul_comm (↑(volume t):ℝ)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (logFactor_mono (Nat.le_add_right _ _))) _)
    (by positivity)

theorem motion (p : 3/2 < σ) (m : 6 ≤ k) (l : 1 ≤ d)
    (h : ∀ i, Thin (T i) (X i)) (f : I → Mem F)
    (c : ∀ i, ∃ b : Witness (T i) (reset (T i) (X i)), b.One (f i)) :
    ∃ Y : I → Cabinet F × Grid F,
      Paced F (fun i => source (T i) (X i) (f i)) Y
        (fun i => (T i).bill σ k) (fun i => (T i).limit d) ∧
      ∀ i, Produced (T i) (reset (T i) (X i)) (f i) (Y i) := by
  have u : 0 < σ - 3/2 := by linarith
  have a := fun i => (h i).cert
  have e (i) : Uncut.Extra.Prepared (size (T i) (X i))
      (z (T i) (X i) (f i)) (values (T i) (X i) (f i)) := by
    obtain ⟨b,r⟩ := c i
    exact b.prepared (f i) (a i) r
  obtain ⟨Y,r,y⟩ := Flag.Source.arbitrary u e (fun i => (a i).padded (f i))
    (fun i => (a i).supported (f i)) (fun _ => le_rfl)
  have w := launch_cost p (show 2 ≤ k by omega) l h f
  refine ⟨Y,w.seq ?_,fun i => ⟨(y i).1,(y i).2.1,(y i).2.2⟩⟩
  exact higher_reserve (r.grow (Digit.scale σ 72000 6)
    (fun i => motion_rate _ p.le (by ring) m)) 72001
    (fun i => scaled_lag _ l)

end NR15.Tier.Study
