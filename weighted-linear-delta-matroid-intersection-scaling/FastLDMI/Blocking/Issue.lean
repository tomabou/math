import FastLDMI.Blocking.RootExtract

/-! Charged root solver from a graded table. The actual number of
extensions is returned and used in the running-time bound. -/

namespace FastLDMI.Blocking.Root
open LDMI Finset MM Emit

variable {K : Type} [Field K] {N n m k d : ℕ}
    {G : Records (Fin N) K} {S : Finset (Fin N)}
    {s : Shape n} {a : s.Tape (Fin N)} {w : Web K s} {f : Fin m → Fin N}
variable {u : Data K N} {b : Fin n → Fin N}
variable {X : Finset (Fin N)} {r : s.Masks} {v : Film K N}
variable [DecidableEq K] {g : Seed} {ε C : ℝ} {t : ℕ}

structure ChosenRoot (G : Records (Fin N) K) (S : Finset (Fin N))
    (t : ℕ) (a : Support N × ℕ) : Prop where
  grant : Grant G S t a.1.1.toFinset a.1.2.toFinset a.2
  unique : a.1.1.Nodup
  same : a.1.2.Nodup

def issue (g : Seed) (t d : ℕ) (u : Data K N) : Result (Support N × ℕ) :=
  let y := film u d
  let z := solveMasks g y.value.shape t y.value.board
  let x := extract u y.value z.value.1
  ⟨(x.value,z.value.2),2+y.cost+2+4+z.cost+1+3+x.cost+1+2⟩

theorem scale_mono {i j t : ℕ} (h : i ≤ j) (he : 0 < ε) :
    scale i t ε ≤ scale j t ε := by
  unfold scale
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr h) (by linarith))
    (Real.sqrt_nonneg _)

theorem scale_quad {n : ℕ} (h : 1 ≤ n) (he : 0 < ε) (t : ℕ) :
    (n:ℝ)^2 ≤ scale n t ε := by
  have a : 1 ≤ (n:ℝ) := by exact_mod_cast h
  have b : 1 ≤ Real.sqrt (1+(t:ℝ)) := Real.le_sqrt_of_sq_le (by simp)
  exact (show (n:ℝ)^2 ≤ (n:ℝ)^(2+ε) by
    simpa using Real.rpow_le_rpow_of_exponent_le a (show (2:ℝ) ≤ 2+ε by linarith)).trans
      (le_mul_of_one_le_right (by positivity) b)

private theorem charge {i j n a b l q : ℕ} (h : Rate g ε C) (he : 0 < ε)
    (e : n ≤ i+(j+1)) (p : a ≤ 140*(i+1)*(i+(j+1)))
    (k : (b:ℝ) ≤ (overhead C ε + 120)*scale n q ε) (r : l ≤ 37+42*i+44*n) :
    ((2+a+2+4+b+1+3+l+1+2:ℕ):ℝ) ≤ (overhead C ε + 420)*scale (i+(j+1)) q ε := by
  let v := i+(j+1)
  have bd : 2+a+2+4+1+3+l+1+2 ≤ 300*v^2 := by
    unfold v; nlinarith only [e,p,r,Nat.zero_le i,Nat.zero_le j]
  have bd' : ((2+a+2+4+1+3+l+1+2:ℕ):ℝ) ≤ 300*scale v q ε :=
    (show _ ≤ 300*(v:ℝ)^2 from by exact_mod_cast bd).trans
      (mul_le_mul_of_nonneg_left (scale_quad (show 1 ≤ v by unfold v; omega) he q) (by norm_num))
  have hc := h.pos
  have z := k.trans (mul_le_mul_of_nonneg_left (scale_mono e he)
    (by unfold overhead groupRate; positivity))
  unfold v at bd'
  push_cast at bd' ⊢
  linarith

theorem issue_spec (h : Exact G S u) (f : Frame G S d) (e : Rate g ε C)
    (he : 0 < ε) (t : ℕ) :
    let y := issue g t d u
    ChosenRoot G S t y.value ∧
    (y.cost:ℝ) ≤ (overhead C ε + 420)*scale (N+(d+1)) y.value.2 ε := by
  obtain ⟨b,a⟩ := film_spec h f
  let v := (film u d).value
  obtain ⟨j,k⟩ := solveMasks_rate e he b.shown.skew t
  let z := solveMasks g v.shape t v.board
  obtain ⟨l,r⟩ := extract_spec h v z.value.1
  refine ⟨⟨?_,l.unique,l.same⟩,charge e he b.bound a k r⟩
  change Grant G S t (extract u v z.value.1).value.1.toFinset
    (extract u v z.value.1).value.2.toFinset z.value.2
  rw [l.start,l.steps]
  exact b.shown.grant j

end FastLDMI.Blocking.Root
