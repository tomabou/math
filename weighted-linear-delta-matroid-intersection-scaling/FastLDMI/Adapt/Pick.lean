import FastLDMI.Adapt.Step
import FastLDMI.Tier.Limited.Shear

/-!
# Deterministic minimum and per-row construction

A reduction keeps one candidate index. Four scalar reads, zero tests,
a price comparison and Boolean operations determine every replacement.
The support list is collected once, at the time the row is normalized.
-/

namespace FastLDMI.Adapt

open Matrix Finset LDMI Polar Polar.Frontier MM MM.Schur TimeSplit Sweep
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {m n k r p H u M N : ℕ} {d : Bank} {C ε : ℝ}
  {i j b : Fin n} {t s : Fin k} {f g x y : Fin n → K}
  {q : Fin n → ℤ} {ℓ : Fin k → ℤ} {Z : Zones k n}
  {X Y V : Rect K k n}
variable {a : Stage K n} {w v : Fin k → Stage K n} {o : Output K k n}

variable [DecidableEq K] {hn : 0 < n} {z : Flags n} {b₀ : ℤ}

def preferred (q : Fin n → ℤ) (x : Fin n → K) (i j : Fin n) : Bool :=
  let a := decide (x i ≠ 0)
  let b := decide (x j = 0)
  let c := decide (q i ≤ q j)
  a && (b || c)

def pick (hn : 0 < n) (q : Fin n → ℤ) (x : Fin n → K) :
    List (Fin n) → Result (Fin n)
  | [] => ⟨⟨0,hn⟩,1+1⟩
  | i::xs =>
    let y := pick hn q x xs
    ⟨if preferred q x i y.value then i else y.value,
      1+1+1+y.cost+1+2+2+2+2+1+1+1+1+1+1+1⟩

theorem pick_best (hn : 0 < n) (q : Fin n → ℤ) (x : Fin n → K) (xs : List (Fin n)) :
    let h := (pick hn q x xs).value
    ∀ j ∈ xs, x j ≠ 0 → x h ≠ 0 ∧ q h ≤ q j := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    let h := (pick hn q x xs).value
    intro y j mem active
    have e : preferred q x i h ↔ x i ≠ 0 ∧ (x h = 0 ∨ q i ≤ q h) := by
      simp [preferred]
    by_cases p : preferred q x i h
    · have v := e.mp p
      have r : y = i := if_pos p
      rw [r]
      refine ⟨v.1,?_⟩
      rcases List.mem_cons.mp mem with rfl|g
      · exact le_rfl
      obtain ⟨u,b⟩ := ih _ g active
      exact (v.2.resolve_left u).trans b
    · have r : y = h := if_neg p
      rw [r]
      rcases List.mem_cons.mp mem with rfl|g
      · have w : ¬(x h = 0 ∨ q j ≤ q h) := fun a => p (e.mpr ⟨active,a⟩)
        exact ⟨fun t => w (.inl t),le_of_not_ge fun t => w (.inr t)⟩
      · exact ih _ g active

theorem pick_pivots (hn : 0 < n) (q : Fin n → ℤ) (u : x ≠ 0) :
    Pivots q x (pick hn q x (List.finRange n)).value := by
  have y := pick_best hn q x (List.finRange n)
  have w : ∃ j, x j ≠ 0 := by by_contra! h; exact u (funext h)
  obtain ⟨j,t⟩ := w
  exact ⟨(y _ (by simp) t).1,fun i e => (y _ (by simp) e).2⟩

theorem pick_cost (hn : 0 < n) (q : Fin n → ℤ) (x : Fin n → K) (xs : List (Fin n)) :
    (pick hn q x xs).cost = 2+19*xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [pick,ih,List.length_cons]; omega

/-- The clipping option is a fixed specialization, chosen for tail replay. -/
def selected (cutoff : Bool) (q : Fin n → ℤ) (h : Fin n) (l : ℤ) (x : Fin n → K) :=
  if cutoff then trimFan q h l x else x

omit [DecidableEq K] in
theorem selected_unit (cutoff : Bool) (q : Fin n → ℤ) (h : Fin n) (l : ℤ) (x : Fin n → K) :
    selected cutoff q h l x h = x h := by cases cutoff <;> simp [selected,trimFan]

omit [DecidableEq K] in
theorem selected_zero (cutoff : Bool) (q : Fin n → ℤ) (h : Fin n) (l : ℤ) (z : x j = 0) :
    selected cutoff q h l x j = 0 := by cases cutoff <;> simp [selected,trimFan,z]

omit [DecidableEq K] in
theorem selected_pivot (cutoff : Bool) (l : ℤ) (p : Pivots q x i) :
    Pivots q (selected cutoff q i l x) i :=
  ⟨by rw [selected_unit]; exact p.1,fun j a => p.2 _ (fun z => a (selected_zero _ _ _ _ z))⟩

omit [DecidableEq K] in
theorem selected_divided (q : Fin n → ℤ) (i : Fin n) (l : ℤ) (x : Fin n → K) :
    divided i (selected true q i l x) = trimFan q i l (divided i x) := by
  ext j
  rw [divided,Pi.smul_apply,selected_unit]
  by_cases e : j = i ∨ q j ≤ q i + 2*l <;> simp only [selected,trimFan,divided,e,if_true,if_false,Pi.smul_apply,smul_zero]

def normalize (cutoff : Bool) (hn : 0 < n) (x : Fin n → K) (q : Fin n → ℤ) (z : Flags n)
    (l : ℤ) : Result (Stage K n × (Fin n → ℤ)) :=
  let h := pick hn q x (List.finRange n)
  let t := tabulate (Bound.given n) fun j =>
    ⟨selected cutoff q h.value l x j,1+1+2+2+1+1+1+1+1+2+1⟩
  let v := tabulate (Bound.given n) fun j => ⟨(t.value h.value)⁻¹ * t.value j,2+1+2+1⟩
  let r := tabulate (Bound.given n) fun j =>
    ⟨v.value j - if h.value = j then 1 else 0,2+1+1+1+1⟩
  let b := gather z (List.finRange n)
  let a := Stage.mk h.value t.value v.value r.value q l z b.value.items
  let u := tabulate (Bound.given n) fun j => ⟨a.pay q j,2+2+1+1+1+1+1+1+1+1⟩
  ⟨(a,u.value),1+1+h.cost+1+t.cost+1+v.cost+1+r.cost+1+b.cost+1+8+1+u.cost+2⟩

structure AtRow (cutoff : Bool) (x : Fin n → K) (q : Fin n → ℤ) (z : Flags n) (l : ℤ)
    (a : Stage K n) : Prop where
  valid : a.Valid
  extract : a.row = selected cutoff q a.hub l x
  pivot : Pivots q x a.hub
  lower : a.price = q
  zone : a.scope = z
  length : a.len = l

omit [DecidableEq K] in
theorem AtRow.row {l : ℤ} (p : AtRow false x q z l a) : a.row = x := p.extract

theorem normalize_spec (cutoff : Bool) (hn : 0 < n) (q : Fin n → ℤ) (u : x ≠ 0) (z : Flags n) (l : ℤ) :
    let y := normalize cutoff hn x q z l
    AtRow cutoff x q z l y.value.1 ∧ y.value.2 = y.value.1.pay q ∧ y.cost ≤ 128*n := by
  simp only [normalize,tabulate_uniform,pick_cost,(gather_spec ..).1,(gather_spec ..).2,
    List.length_finRange]
  refine ⟨⟨⟨selected_pivot _ _ (pick_pivots hn q u),rfl,?_,rfl⟩,rfl,pick_pivots hn q u,rfl,rfl,rfl⟩,trivial,?_⟩
  · ext j
    simp only [Pi.sub_apply,Star.delta]
  · unfold loopCost
    omega

end
end FastLDMI.Adapt
