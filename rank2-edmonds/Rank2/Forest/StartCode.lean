import Rank2.Forest.FirstCode

/-! Correctness and accounting for the charged divisor test, including
the regular and the zero divisor branches. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Frame.Program
open Code Run

variable {I J K : Type} [Field K] [DecidableEq K] [DecidableEq I]
    [Fintype I] [Online.Address I] [Online.Address J] [Fintype J] {A B : Wire} {x : A K} {g : Gauge K} {h t w b : ℕ}
    {M : Matrix I J K} {m : Bank A I J} {F : Data I J K} {R : Input A I J}
    {W : Matrix I Unit K} {U : Matrix Unit J K}
    {a : Bank A I Unit} {u : Bank A Unit J}
    {k : Tail A B I J} {P : B K → Prop}

omit [Field K] [DecidableEq K] in
theorem fall_bounds (n h : ℕ) : h ≤ holdH n h ∧ holdH n h ≤ fallH n h ∧
    fallH n h ≤ firstH n h ∧ stepH n h ≤ firstH n h :=
  ⟨holdH_ge _ _,exchangeH_ge _ _,by unfold firstH; omega,by unfold firstH; omega⟩

omit [Online.Address I] [Online.Address J] [DecidableEq K] [DecidableEq I] [Fintype I] [Fintype J] in
theorem Bounded.mono {d : ℕ} (hf : Bounded g h F) (hh : h ≤ d) : Bounded g d F :=
  ⟨hf.1.mono hh,hf.2.mono hh⟩
omit [Online.Address J] in
theorem fall_runs (hv : Valid M F) (hr : Ready g R x F 4 h)
    (hm : Delivers g m x M 4 h) (ha : Delivers g a x W 4 h)
    (hu : Delivers g u x U 4 h) (hh : 2 ≤ h)
    (hn : divisor (F.left*W) (induced F.labels U) = 0)
    (hk : ∀ G, First M F W U G → Bounded g (firstH (Fintype.card I) h) G →
      Runs g (k G.labels) (x,state G) P w b) :
    Runs g (singularCode m R F.labels a u k) x P
      (fallW (Fintype.card I) (Fintype.card J) + w)
      (max (firstH (Fintype.card I) h) b) := by
  let n := Fintype.card I
  let j := Fintype.card J
  obtain ⟨hh₁,hh₂,hh₃,_⟩ := fall_bounds n h
  have hi := induced_ok F.labels hu (by decide) hh
  unfold singularCode
  refine (Branch.sorted_runs (pick_meets hr ha hi)
    (v := stepW n j + (replaceW n j + w))
    (b := max (fallH n h) b) ?_).weaken ?_ ?_
  · rintro (_|i) he
    · obtain ⟨i,hh⟩ := divisor_failure hn
      exact (of_decide_eq_false (he i) hh).elim
    · have he' : induced F.labels U () i * (F.left*W) i () ≠ 0 := of_decide_eq_true he
      have hs := avoid_ok hi i
      have hh' : h ≤ 2*h+7 := by omega
      obtain ⟨ht,hf⟩ := step_meets F.labels (hr.weaken (by decide) hh')
        (ha.weaken (by decide) hh') (hs.weaken (by decide) le_rfl)
        (hu.weaken (by decide) hh')
      have hrow := replacement_exists (hv.middle (restored hn he')).1 i
      have hg := replace_runs (k := k) (hm.weaken le_rfl hh₁) hf (hh.trans hh₁) hrow
        (fun c hc hG => hk _ (.drop i c hn he' hc) (hG.mono hh₃))
      exact (Runs.after ht hg).weaken le_rfl (max_le (hh₂.trans (le_max_left ..)) le_rfl)
  · unfold fallW n j
    ring_nf
    omega
  · have hc : chooseH n h ≤ firstH n h := by unfold firstH; omega
    exact max_le (hc.trans (le_max_left ..)) (max_le_max hh₃ le_rfl)

def testW (n : ℕ) := n * (2*(10*n+5)+2) + 3

omit [Online.Address J] [DecidableEq I] [Fintype J] in
theorem test_gives (hr : Ready g R x F 4 h) (ha : Delivers g a x W 4 h)
    (hu : Delivers g u x U 4 h) (hh : 2 ≤ h) :
    Gives g (divisorCode (Bank.fixed R.left a) (inducedCode F.labels u)) x
      (divisor (F.left*W) (induced F.labels U))
      (testW (Fintype.card I)) (testH (Fintype.card I) h) := by
  let n := Fintype.card I
  have ht := hr.left.fixed ha
  rw [show h+h+2+3 = 2*h+5 by omega] at ht
  have hi := induced_ok F.labels hu (by decide) hh
  exact divisor_gives (w := 10*n+5) (h := h+prodH n h)
    (ht.weaken (by unfold n; omega) (by unfold prodH n; omega))
    (hi.weaken (by omega) (by omega))
omit [Online.Address J] in
theorem first_runs (hv : Valid M F) (hr : Ready g R x F 4 h)
    (hm : Delivers g m x M 4 h) (ha : Delivers g a x W 4 h)
    (hu : Delivers g u x U 4 h) (hh : 2 ≤ h)
    (hk : ∀ G, First M F W U G → Bounded g (firstH (Fintype.card I) h) G →
      Runs g (k G.labels) (x,state G) P w b) :
    Runs g (firstCode m R F.labels a u k) x P
      (firstW (Fintype.card I) (Fintype.card J) + w)
      (max (firstH (Fintype.card I) h) b) := by
  let n := Fintype.card I
  let j := Fintype.card J
  unfold firstCode
  refine (Runs.zero (test_gives hr ha hu hh)
    (v := fallW n j + w) (b := max (firstH n h) b) ?_ ?_).weaken ?_ ?_
  · exact fun hn => fall_runs hv hr hm ha hu hh hn hk
  · intro hn
    have hi := induced_ok F.labels hu (by decide) hh
    obtain ⟨ht,hf⟩ := step_meets F.labels (hr.weaken (by decide) le_rfl)
        (ha.weaken (by decide) le_rfl) (hi.weaken (by decide) le_rfl)
        (hu.weaken (by decide) le_rfl)
    have hs : stepH n h ≤ firstH n h := (fall_bounds n h).2.2.2
    exact (Runs.after ht (hk _ (.rank hn) (hf.mono hs))).weaken
      (by unfold fallW n j; omega) (max_le_max hs le_rfl)
  · unfold n j firstW fallW replaceW testW stepW
    ring_nf
    omega
  · unfold n firstH
    omega

end Rank2.Forest.Frame.Program
