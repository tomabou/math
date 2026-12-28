import GMP.Outer.Scales

/-!
# Computing the table policy from the actual length and vertex count

The four scalar fields of a request are the length, the cap, a regime
number (H1, J2, J3, near) and the packed-mode flag. Integer thresholds
and all floor operations use charged scalar instructions.
-/

namespace GMP.Outer

open GMP.Cost GMP.Reduction.ArrayCode

abbrev Params := ℕ × ℕ × ℕ × Bool

def atLeastOne (b : ℕ) :=
  branch (Cost.eq b 0) (fun _ => ret 1) (fun _ => ret b)

def high (n ℓ : ℕ) : Run Params :=
  Cost.bind (Cost.add n 1) fun cap => ret (ℓ,cap,0,false)

def intermediate (u code n ℓ : ℕ) : Run Params :=
  Cost.bind (bisect n (quotaTest u n ℓ)) fun b =>
  Cost.bind (atLeastOne b) fun cap =>
  ret (ℓ,cap,code,false)

def near (n ℓ : ℕ) : Run Params :=
  Cost.bind (bits n) fun width =>
  Cost.bind (Cost.mul ℓ ℓ) fun sq =>
  Cost.bind (Cost.div n sq) fun b =>
  Cost.bind (atLeastOne b) fun cap =>
  Cost.bind (Cost.add b 2) fun z =>
  Cost.bind (power 10000 z) fun target =>
  Cost.bind (Cost.le target width) fun packed =>
  ret (ℓ,cap,3,packed)

def configure (n ℓ : ℕ) : Run Params :=
  branch (within 1 8 n ℓ) (fun _ => high n ℓ) (fun _ =>
    branch (within 3 13 n ℓ) (fun _ => intermediate 128 1 n ℓ) (fun _ =>
      branch (within 999 2000 n ℓ) (fun _ => intermediate 160 2 n ℓ)
        (fun _ => near n ℓ)))

/-- A mathematical description of the requested specialization. -/
def params (n ℓ : ℕ) : Params :=
  (ℓ, Policy.limit n ℓ,
    if ℓ^8 ≤ n then (0,false) else
    if ℓ^13 ≤ n^3 then (1,false) else
    if ℓ^2000 ≤ n^999 then (2,false) else (3,Policy.packed n ℓ))

variable {n ℓ u : ℕ} {p : ℝ}

theorem positive_eq (b : ℕ) : atLeastOne b = (max 1 b,2) := by
  by_cases zero : b = 0
  · simp [atLeastOne,branch,Cost.eq,ret,zero]
  simp [atLeastOne,branch,Cost.eq,ret,zero,max_eq_right (show 1 ≤ b by omega)]

theorem quota_spec (hn : 0 < n) (hl : 0 < ℓ) (hu : 0 < u) (hu' : u ≤ 160)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hpu : p * (u : ℝ) = 64) :
    (bisect n (quotaTest u n ℓ)).1 = Policy.rounded n ℓ u ∧
    (bisect n (quotaTest u n ℓ)).2 ≤ 11+1200*Time.width n := by
  have room := Policy.quota_le_vertices hn hl hp hp'
  have ok := Policy.integer_quota (n := n) hl hu.ne' hpu
  rw [Policy.rounded_eq room ok]
  have test (x : ℕ) : (quotaTest u n ℓ x).1 = true ↔ x ≤ Time.cap n ℓ p := by
    rw [quotaTest_eq]
    exact decide_eq_true_iff.trans (ok x)
  have price (x : ℕ) : (quotaTest u n ℓ x).2 ≤ 1190 := by
    rw [quotaTest_eq]
    have a := ticks_bound u
    have b := ticks_bound 64
    have c := ticks_bound 63
    dsimp only
    omega
  obtain ⟨result,cost⟩ := bisect_spec room test price
  exact ⟨result,cost.trans (by have := bisection_width n; omega)⟩

theorem intermediate_spec (hn : 0 < n) (hl : 0 < ℓ) (hu : 0 < u) (hu' : u ≤ 160)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hpu : p * (u : ℝ) = 64) (code : ℕ) :
    (intermediate u code n ℓ).1 = (ℓ,max 1 (Policy.rounded n ℓ u),code,false) ∧
    (intermediate u code n ℓ).2 ≤ 15+1200*Time.width n := by
  obtain ⟨out,cost⟩ := quota_spec hn hl hu hu' hp hp' hpu
  simp only [intermediate,Cost.bind,out,positive_eq,ret]
  exact ⟨trivial,by omega⟩

theorem near_spec (n ℓ : ℕ) :
    (near n ℓ).1 = (ℓ,max 1 (n / ℓ^2),3,Policy.packed n ℓ) ∧
    (near n ℓ).2 ≤ 40020+9*Time.width n := by
  obtain ⟨out,cost⟩ := bits_spec n
  unfold Time.width at cost
  simp only [near,Cost.bind,out,Cost.mul,Cost.div,Cost.add,Cost.le,ret,
    positive_eq,power_eq,pow_two,Policy.packed,Time.width]
  exact ⟨trivial,by have := ticks_bound 10000; omega⟩

theorem configure_spec (hn : 0 < n) (hl : 0 < ℓ) :
    (configure n ℓ).1 = params n ℓ ∧
    (configure n ℓ).2 ≤ 53000+1200*Time.width n := by
  have a := ticks_bound 1
  have b := ticks_bound 8
  have c := ticks_bound 3
  have d := ticks_bound 13
  have e := ticks_bound 999
  have f := ticks_bound 2000
  simp only [configure,within_eq,pow_one,branch,decide_eq_true_eq,params,Policy.limit]
  by_cases h₁ : ℓ^8 ≤ n
  · simp only [ite_eq_left h₁,high,Cost.bind,Cost.add,ret]
    exact ⟨trivial,by omega⟩
  simp only [ite_eq_right h₁]
  by_cases h₂ : ℓ^13 ≤ n^3
  · obtain ⟨eq,cost⟩ := intermediate_spec (p := 1/2) (u := 128) hn hl
      (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) 1
    simp only [ite_eq_left h₂]
    exact ⟨eq,by omega⟩
  simp only [ite_eq_right h₂]
  by_cases h₃ : ℓ^2000 ≤ n^999
  · obtain ⟨eq,cost⟩ := intermediate_spec (p := 2/5) (u := 160) hn hl
      (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) 2
    simp only [ite_eq_left h₃]
    exact ⟨eq,by omega⟩
  obtain ⟨eq,cost⟩ := near_spec n ℓ
  simp only [ite_eq_right h₃]
  exact ⟨eq,by omega⟩

end GMP.Outer
