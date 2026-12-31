import NR53.RelayCredit

/-! A refresh must cross the boundary of the set of falling axes. Every deactivation is therefore paid by a distinct activation on the same side. Interval retuning and movement never change the cardinality. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm.Relay
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j h r s t w c l : ℕ}
variable {u : Plan} {z : Banks} {P : Clocks} {K : Keys} {Q V : Axis}
  {a : Front.Drive F} {v : Held.Frame F} {g : Routing}
variable {x : Book} {d d' : Data} {q : Order} {p : Scan F} {r₀ : Jump} {y : State} {B : ℝ}
variable {b₀ : Initial} {ops : Mem Order} {board : Mem (Held.Frame F)} {ref : Mem (Front.Drive F)}
variable {b : Bool} {s₀ : Status}

def falling (u : Plan) (b : Bool) (s : Status) :=
  (Finset.range (sources u b)).filter (fun i => s.2.1 b i = -1)

def beginOne (q : Order) (b : Bool) :=
  if tag q = 1 ∧ dir q = b ∧ rate q = -1 then 1 else 0
def crossOne (q : Order) (b : Bool) :=
  if tag q = 1 ∧ dir q = b then 1 else 0

@[simp] theorem falls_iff :
    i ∈ falling u b s₀ ↔ i < sources u b ∧ s₀.2.1 b i = -1 := by simp [falling]

theorem Allowed.shift (l : Allowed u s₀ q v w a) (e : tag q ≠ 1) :
    falling u b (after s₀ q a) = falling u b s₀ := by
  ext i
  rw [falls_iff,falls_iff]
  refine and_congr_right fun g => ?_
  unfold Allowed Legal at l
  unfold after
  split_ifs at l ⊢
  · exact (l.2.2 b i g).symm
  · change frontSpeed a b i = -1 ↔ s₀.2.1 b i = -1
    have z : s₀.2.1 b i = frontSpeed a b i := l.rates b i g
    rw [z]
  · rfl

theorem Allowed.change (_l : Allowed u s₀ q v w a) (e : tag q = 1) (r : dir q ≠ b) :
    falling u b (after s₀ q a) = falling u b s₀ := by
  ext i
  simp only [falls_iff,after,e,show (1:ℕ) ≠ 0 by decide,↓reduceIte]
  rw [point_rate,ite_eq_right (fun g => r g.1.symm)]

theorem Allowed.switch (l : Allowed u s₀ q v w a) (e : tag q = 1) :
    falling u (dir q) (after s₀ q a) =
      if rate q = -1 then insert (axis q) (falling u (dir q) s₀)
      else (falling u (dir q) s₀).erase (axis q) := by
  simp only [Allowed,Legal,e,show (1:ℕ) ≠ 0 by decide,↓reduceIte] at l
  have r : axis q < sources u (dir q) := l.1
  ext i
  simp only [falls_iff,after,e,show (1:ℕ) ≠ 0 by decide,↓reduceIte]
  rw [point_rate]
  by_cases z : i = axis q
  · subst i
    split_ifs <;> simp_all [falls_iff]
  · split_ifs <;> simp_all [falls_iff]

/-! Count maximal falling intervals from rest. At every prefix, starts minus ends equal the number of currently falling axes, separately on each side. -/
def starts (ops : Mem Order) (b : Bool) (n : ℕ) :=
  ∑ i ∈ Finset.range n, beginOne (ops i) b

theorem Allowed.balance (l : Allowed u s₀ q v w a) :
    (falling u b (after s₀ q a)).card + crossOne q b =
    (falling u b s₀).card + 2*beginOne q b := by
  by_cases e : tag q = 1
  · by_cases g : dir q = b
    · subst b
      rw [l.switch e]
      simp only [Allowed,Legal,e,show (1:ℕ) ≠ 0 by decide,↓reduceIte] at l
      have r : axis q < sources u (dir q) := l.1
      have s : rate q = -1 ↔ s₀.2.1 (dir q) (axis q) ≠ -1 := l.2.2
      by_cases t : rate q = -1
      · have z : axis q ∉ falling u (dir q) s₀ :=
          fun h => s.mp t (falls_iff.mp h).2
        simp [e,t,card_insert_of_notMem z,beginOne,crossOne]
      · have z : axis q ∈ falling u (dir q) s₀ :=
          falls_iff.mpr ⟨r,by by_contra e;exact t (s.mpr e)⟩
        simpa [e,t,beginOne,crossOne] using card_erase_add_one z
    rw [l.change e g]
    simp [beginOne,crossOne,g]
  rw [l.shift e]
  simp [beginOne,crossOne,e]

theorem Valid.starts_eq (l : Valid b₀ ops board ref w n) (v : i ≤ n) :
    (falling (boot b₀).1 b (model b₀ ops ref i)).card + edges ops b i = 2*starts ops b i := by
  induction i with
  | zero =>
    have e : falling (boot b₀).1 b (view (fresh b₀)) = ∅ := by
      ext j;simp [view,fresh,idle]
    change (falling _ _ (view (fresh _))).card + _ = _
    simp [e,starts,edges]
  | succ i ih =>
    specialize ih (Nat.le_of_succ_le v)
    have t := (l i v).balance (b:=b)
    rw [edges,sum_range_succ,starts,sum_range_succ,mul_add]
    change (falling _ _ (after (model b₀ ops ref i) _ _)).card +
      (edges ops b i + crossOne (ops i) b) = 2*starts ops b i + 2*beginOne (ops i) b
    omega

theorem Valid.edges_le (l : Valid b₀ ops board ref w n) :
    edges ops b n ≤ 2*starts ops b n :=
  (Nat.le_add_left _ _).trans_eq (l.starts_eq le_rfl)

end NR53.Alarm.Relay
