import WLMI.Height.Frames

/-!
# A concrete integral gauge in a power basis

Only the monic relation of degree n+1 is needed for the upper bounds. The
interpretation as actual unique coordinates uses linear independence.
-/
noncomputable section
namespace WLMI.Height
open Finset

variable {K α : Type} [Field K] {n a b H : ℕ} {θ x y : K}
  {c : Fin (n+1) → ℤ}

/-- Evaluation of the integer coordinate vector at θ. -/
def value (θ : K) (z : Fin (n+1) → ℤ) : K :=
  ∑ i, (z i : K) * θ^(i:ℕ)

/-- An integral representative in the supplied power basis. -/
def Coords (n : ℕ) (θ : K) (b : ℕ) (x : K) : Prop :=
  ∃ z : Fin (n+1) → ℤ, (∀ i, |z i| ≤ 2^b) ∧ x = value θ z

theorem Coords.mono (h : Coords n θ a x) (ha : a ≤ b) : Coords n θ b x := by
  obtain ⟨z,hz,he⟩ := h
  exact ⟨z,fun i => (hz i).trans (pow_le_pow_right₀ (by decide) ha),he⟩

theorem Coords.int (θ : K) (n : ℕ) {z : ℤ} (hz : |z| ≤ 2^b) : Coords n θ b (z:K) := by
  refine ⟨fun i => if i = 0 then z else 0,fun i => ?_,?_⟩
  · by_cases hi : i = 0 <;> simp [hi,hz]
  · simp [value]

theorem Coords.neg (h : Coords n θ b x) : Coords n θ b (-x) := by
  obtain ⟨z,hz,rfl⟩ := h
  exact ⟨fun i => -z i,fun i => by simpa using hz i,by simp [value]⟩

theorem Coords.add (hx : Coords n θ b x) (hy : Coords n θ b y) :
    Coords n θ (b+1) (x+y) := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  refine ⟨fun i => u i + v i,fun i => ?_,?_⟩
  · exact (abs_add_le _ _).trans ((add_le_add (hu i) (hv i)).trans_eq
      (by rw [pow_succ,mul_two]))
  · simp [value,add_mul,sum_add_distrib]

theorem Coords.smul {r : ℤ} (hr : |r| ≤ 2^a) (hx : Coords n θ b x) :
    Coords n θ (a+b) ((r:K)*x) := by
  obtain ⟨u,hu,rfl⟩ := hx
  refine ⟨fun i => r * u i,fun i => ?_,?_⟩
  · rw [abs_mul,pow_add]
    exact mul_le_mul hr (hu i) (abs_nonneg _) (by positivity)
  · simp [value,mul_sum,mul_assoc]

theorem Coords.shift (hc : ∀ i, |c i| ≤ 2^H) (he : θ^(n+1) = value θ c)
    (hx : Coords n θ b x) : Coords n θ (b + H + 1) (x*θ) := by
  obtain ⟨u,hu,rfl⟩ := hx
  let v := Fin.cases (motive:=fun _ : Fin (n+1) => ℤ) 0 (fun i => u i.castSucc)
  have hv : Coords n θ b (value θ v) := by
    refine ⟨v,?_,rfl⟩
    intro i
    cases i using Fin.cases with
    | zero => simp [v]
    | succ j => simpa [v] using hu j.castSucc
  have hv' : value θ v = (∑ i : Fin n, (u i.castSucc : K) * θ^(i:ℕ)) * θ := by
    rw [value,Fin.sum_univ_succ,sum_mul]
    simp [v,pow_succ,mul_assoc]
  have ht : Coords n θ H (θ^(n+1)) := ⟨c,hc,he⟩
  have hu' : value θ u * θ = value θ v + (u (Fin.last n) : K) * θ^(n+1) := by
    rw [hv',value,Fin.sum_univ_castSucc,add_mul]
    simp [pow_succ,mul_assoc]
  rw [hu']
  exact (hv.mono (Nat.le_add_right _ H)).add (ht.smul (hu _))

theorem Coords.shifts (hc : ∀ i, |c i| ≤ 2^H) (he : θ^(n+1) = value θ c)
    (hx : Coords n θ b x) (j : ℕ) : Coords n θ (b + j*(H+1)) (x*θ^j) := by
  induction j with
  | zero => simpa
  | succ j ih =>
    rw [pow_succ,← mul_assoc,Nat.succ_mul,← Nat.add_assoc,← Nat.add_assoc]
    exact ih.shift hc he

theorem Coords.sum_bound (s : Finset α) {u : α → K}
    (h : ∀ i ∈ s, Coords n θ b (u i)) :
    Coords n θ (b+s.card) (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact ⟨fun _ => 0,by simp,by simp [value]⟩
  | @insert i s hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,← Nat.add_assoc]
    exact ((h i (mem_insert_self ..)).mono (Nat.le_add_right _ _)).add
      (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem Coords.mul (hc : ∀ i, |c i| ≤ 2^H) (he : θ^(n+1) = value θ c)
    (hx : Coords n θ a x) (hy : Coords n θ b y) :
    Coords n θ (a+b+(n*(H+1)+(n+1))) (x*y) := by
  obtain ⟨u,hu,rfl⟩ := hx
  rw [value,sum_mul,← Nat.add_assoc]
  have hs : (univ : Finset (Fin (n+1))).card = n+1 := by simp
  refine (Coords.sum_bound (b:=a+b+n*(H+1)) univ ?_).mono (by rw [hs])
  intro j _
  rw [mul_assoc,mul_comm (θ^_)]
  exact ((hy.shifts hc he j.val).smul (hu j)).mono (by
    rw [← Nat.add_assoc]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ j.isLt)) _)

/-- The concrete gauge of a monic power relation of degree n+1. -/
def powerGauge (hc : ∀ i, |c i| ≤ 2^H) (he : θ^(n+1) = value θ c) : Gauge K where
  short := Coords n θ
  loss := n*(H+1)+(n+1)
  mono h h' := h'.mono h
  zero _ := ⟨fun _ => 0,by simp,by simp [value]⟩
  one := by simpa using Coords.int (b:=0) θ n (z:=1) (by simp)
  neg h := h.neg
  plus hx hy := hx.add hy
  times hx hy := hx.mul hc he hy

end WLMI.Height
end
