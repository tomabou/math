import FastLDMI.HI.Frozen

/-!
The equality case of the cut lower bound. A matched edge contributes
its nonnegative slack at both ends. Each crossing of a cut contributes
once, at the end inside the cut. Subtracting the parity tax leaves a sum
of nonnegative terms, in the integers and in arbitrary characteristic.
-/

namespace FastLDMI.Blocking
open LDMI Finset

variable {V : Type} [DecidableEq V] {s : Finset V} {m : V → V}

omit [DecidableEq V] in
theorem sum_mate (h : Paired m s) (p : V → ℤ) :
    ∑ x ∈ s, p (m x) = ∑ x ∈ s, p x := by
  refine sum_bij (fun x _ => m x) (fun _ hx => h.mem hx) ?_ ?_ (fun _ _ => rfl)
  · intro x hx y hy eq
    exact (h.inv hx).symm.trans ((congrArg m eq).trans (h.inv hy))
  · intro x hx
    exact ⟨m x,h.mem hx,h.inv hx⟩

def exits (C : Finset V) (m : V → V) (x : V) : ℤ :=
  if x ∈ C ∧ m x ∉ C then 1 else 0

theorem exits_sum (h : Paired m s) (C : Finset V) :
    ∑ x ∈ s, exits C m x = ((ports (s ∩ C) m).card : ℤ) := by
  have eq : ports (s ∩ C) m = s.filter fun x => x ∈ C ∧ m x ∉ C := by
    ext i
    rw [h.port_iff inter_subset_left,mem_filter]
    by_cases hi : i ∈ s
    · simp [hi,h.mem hi]
    · simp [hi]
  rw [eq]
  simp [exits]

def amount (L : CutList V) (s : Finset V) (m : V → V) : ℤ :=
  (L.map fun e => (e.2 : ℤ) * (ports (s ∩ e.1) m).card).sum

theorem sum_distance (h : Paired m s) (L : CutList V) :
    ∑ i ∈ s, CutList.dist L i (m i) = 2 * amount L s m := by
  induction L with
  | nil => simp [CutList.dist,amount]
  | cons e L ih =>
    have step (i : V) (hi : i ∈ s) :
        CutList.dist (e::L) i (m i) =
          (e.2:ℤ) * (exits e.1 m i + exits e.1 m (m i)) + CutList.dist L i (m i) := by
      by_cases a : i ∈ e.1 <;> by_cases b : m i ∈ e.1 <;>
        simp [CutList.dist,exits,h.inv hi,a,b]
    rw [sum_congr rfl step,sum_add_distrib,← mul_sum,sum_add_distrib,
      sum_mate h (exits e.1 m),exits_sum h,ih]
    simp only [amount,List.map_cons,List.sum_cons]
    ring

def exactPorts (L : CutList V) (s : Finset V) (m : V → V) : Prop :=
  ∀ e ∈ L, (ports (s ∩ e.1) m).card = (s ∩ e.1).card % 2

theorem amount_tax (h : Paired m s) (L : CutList V)
    (positive : ∀ e ∈ L, 0 < e.2) :
    CutList.tax L s ≤ amount L s m ∧
    (CutList.tax L s = amount L s m ↔ exactPorts L s m) := by
  induction L with
  | nil => simp [amount,exactPorts]
  | cons e L ih =>
    rw [List.forall_mem_cons] at positive
    obtain ⟨small,eq⟩ := ih positive.2
    have h0 : 0 < (e.2:ℤ) := by exact_mod_cast positive.1
    have hpar := h.cut_parity (inter_subset_left (s₂ := e.1))
    let r := (s ∩ e.1).card % 2
    let c := (ports (s ∩ e.1) m).card
    have hc : (r:ℤ) ≤ c := by
      exact_mod_cast (show r ≤ c from hpar.symm.le.trans (Nat.mod_le c 2))
    have base : (if r = 1 then (e.2:ℤ) else 0) = e.2 * (r:ℤ) := by
      have : r = 0 ∨ r = 1 := by unfold r; omega
      rcases this with a|a <;> simp [a]
    have spend := mul_le_mul_of_nonneg_left hc h0.le
    have cons : amount (e::L) s m = (e.2:ℤ) * c + amount L s m := rfl
    have ports : exactPorts (e::L) s m ↔ c = r ∧ exactPorts L s m := List.forall_mem_cons
    rw [CutList.tax_cons,base,cons,ports]
    refine ⟨add_le_add spend small,?_⟩
    constructor
    · intro total
      have d : (e.2:ℤ) * r = e.2 * (c:ℤ) := by omega
      have cc : (r:ℤ) = c := mul_left_cancel₀ h0.ne' d
      exact ⟨by omega,eq.mp (by omega)⟩
    · rintro ⟨e0,p⟩
      rw [e0,eq.mpr p]

def slack (L : CutList V) (p : V → ℤ) (m : V → V) (x : V) :=
  p x + p (m x) - CutList.dist L x (m x)

theorem balance (h : Paired m s) (L : CutList V) (p : V → ℤ) :
    2 * ((∑ i ∈ s, p i) - CutList.tax L s) =
      (∑ i ∈ s, slack L p m i) + 2 * (amount L s m - CutList.tax L s) := by
  simp only [slack,sum_sub_distrib,sum_add_distrib,sum_mate h p,sum_distance h]
  ring

theorem equality (h : Paired m s) (L : CutList V) (p : V → ℤ)
    (positive : ∀ e ∈ L, 0 < e.2)
    (lower : ∀ i ∈ s, CutList.dist L i (m i) ≤ p i + p (m i)) :
    (∑ i ∈ s, p i) = CutList.tax L s ↔
      (∀ i ∈ s, slack L p m i = 0) ∧ exactPorts L s m := by
  have nn : ∀ i ∈ s, 0 ≤ slack L p m i := fun i hi => sub_nonneg.mpr (lower i hi)
  have e := balance h L p
  have hn := sum_nonneg nn
  obtain ⟨low,iff⟩ := amount_tax h L positive
  rw [← sum_eq_zero_iff_of_nonneg nn,← iff]
  omega

end FastLDMI.Blocking
