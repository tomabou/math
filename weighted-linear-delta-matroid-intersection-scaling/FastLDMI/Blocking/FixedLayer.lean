import FastLDMI.Blocking.FixedFilter
import FastLDMI.Blocking.FixedCost

/-! One complete layer. Search once with the priced HI procedure specialized to
zero prices. If the distance is small, extract a blocking family from the shell.
Use the singleton returned by HI when the layer is long. -/

set_option linter.unusedSectionVars false
namespace FastLDMI.Blocking.Fixed
open LDMI HI Finset MM
noncomputable section

variable {T I K : Type} [DecidableEq T] [DecidableEq I]
    [Fintype T] [Fintype I] [Field K] [DecidableEq K]
    {M : LDMI.Mat (Axes T I) K} {live t u : Finset T} {s q : Finset I}
    {tt : Axis T} {ii : Axis I} {z : Schedule T I (HI.Code.Bank I)}
    {g : Kernels} {ε X Y C D : ℝ} {cap n : ℕ}


structure Move (T I : Type) where
  p : Phase
  terminals : Finset T
  pairs : Finset I

def threshold (T I : Type) [Fintype T] [Fintype I] : ℕ :=
  Nat.sqrt (bankSize T I) + 1

structure Good (M : LDMI.Mat (Axes T I) K) (live : Finset T) (cap : ℕ)
    (a : Move T I) : Prop where
  positive : 0 < a.p.gains
  fits : a.p.gains ≤ cap
  shortest : (plain M live).Shortest a.p.len a.p.gains a.terminals a.pairs
  blocked : a.p.gains < cap → a.p.len < threshold T I →
    (plain M live).Blocked a.p.len a.p.gains a.terminals a.pairs

inductive Found (M : LDMI.Mat (Axes T I) K) (live : Finset T) (cap : ℕ) :
    Option (Move T I) → Prop where
  | none (h : (plain M live).stopped) : Found M live cap none
  | some {a} (h : Good M live cap a) : Found M live cap (some a)

def search (g : Kernels) (tt : Axis T) (ii : Axis I)
    (M : LDMI.Mat (Axes T I) K) (live : Finset T) (cap : ℕ) :
    Result (Option (Move T I)) :=
  let x := materialize tt ii M live
  let z := HI.Code.standard tt ii
  let a := z.shortest x.value
  let cost := x.cost + HI.Code.time z K x.value + 30
  match a with
  | none => ⟨none, cost⟩
  | some (v,F) =>
    if v.distance * v.distance ≤ z.axis.len then
      let b := Regions.block z.axis tt ii z.reserve 0 g.thin cap v.distance F
      ⟨some ⟨⟨v.distance, b.value.2.2⟩, b.value.1, b.value.2.1⟩, cost + b.cost⟩
    else ⟨some ⟨⟨v.distance, 1⟩, v.terminals, v.pairs⟩, cost⟩

def factor : Option (Move T I) → ℕ
  | none => 1
  | some a => Nat.sqrt a.p.gains

theorem small_iff {d : ℕ} :
    d < threshold T I ↔ d*d ≤ bankSize T I := by
  rw [threshold, Nat.lt_succ_iff, Nat.le_sqrt]

def scanRate (Y ε : ℝ) : ℝ :=
  400000000 + 2 * Regions.constant Y ε * (30:ℝ)^(2+ε)

theorem scanRate_pos {p : Seed} (hy : Root.Rate p ε Y) (_he : 0 < ε) :
    0 < scanRate Y ε := by
  have := Regions.constant_pos hy
  unfold scanRate
  positivity

private theorem scale_ground {x y n w : ℕ} (hx : x ≤ 27*n^2)
    (hy : y ≤ 36000000*(w+1)^2) (hz : w+1 ≤ 3*n) (_hn : 0 < n) :
    x + y + 30 ≤ 400000000*n^2 := by
  nlinarith [Nat.mul_self_le_mul_self hz]

theorem search_ground_cost (he : 0 < ε) (hM : Alt M) :
    ((materialize tt ii M live).cost +
      HI.Code.time (HI.Code.standard tt ii) K (materialize tt ii M live).value + 30 : ℕ)
      ≤ (400000000:ℝ) * base (width T I) ε := by
  have x := (materialize_spec (tt:=tt) (ii:=ii) (M:=M) (live:=live)).2
  have y := HI.Code.bound (HI.Code.standard tt ii) K HI.Code.enough
    (materialize tt ii M live).value (by rw [materialize_spec.1]; exact prune_alt hM)
  have z := bank_le (T:=T) (I:=I)
  have nb := width_pos (T:=T) (I:=I)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (base_ge nb he) (by norm_num))
  norm_cast
  change (HI.Code.time _ _ _ ≤ 36000000*(bankSize T I + 1)^2) at y
  exact scale_ground x y z nb

theorem search_extra_cost {p : Seed} (he : 0 < ε) (hy : Root.Rate p ε Y) {k : ℕ} (hk : 0 < k) :
    Regions.constant Y ε * Root.scale (Regions.dimension (bankSize T I)) k ε ≤
      (2 * Regions.constant Y ε * (30:ℝ)^(2+ε)) *
        ((Nat.sqrt k : ℝ) * base (width T I) ε) := by
  have hc := Regions.constant_pos hy
  have hd : (Regions.dimension (bankSize T I):ℝ) ≤ 30 * (width T I:ℝ) := by
    norm_cast
    unfold Regions.dimension
    have := bank_le (T:=T) (I:=I)
    omega
  have hp := Real.rpow_le_rpow (by positivity) hd (show 0 ≤ 2+ε by positivity)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 30) (by positivity)] at hp
  unfold Root.scale base
  rw [add_comm (1:ℝ) (k:ℝ)]
  calc
    _ ≤ Regions.constant Y ε * ((30^(2+ε) * (width T I:ℝ)^(2+ε)) * (2 * Nat.sqrt k)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hp (sqrt_gains hk) (by positivity)
        (by positivity)) hc.le
    _ = _ := by ring

end
end FastLDMI.Blocking.Fixed
