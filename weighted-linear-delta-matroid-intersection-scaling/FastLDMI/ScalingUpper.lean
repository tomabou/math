import FastLDMI.ScalingQuota
import FastLDMI.ScalingBudget
import FastLDMI.Accounting.Budget

/-!
# From observation intervals to the upper-band budget (D31)

Use the supplied search-trace theorem, with the exact number of binary
levels needed for each period. The observations and price movements are
charged to the disjoint intervals that contain them.
-/

namespace FastLDMI.Scaling.Upper

open LDMI.Check

variable {σ ρ T I : Type} {D : Data σ ρ} {n M t c : Nat}
  {a : Bill} {xs : List Bill} {p : Period D} {ps : List (Period D)}

/-- Every price at which the upper-band search is initiated has at least
`M` remaining terminals. There is no condition after the last search. -/
def High (M : Nat) : Nat → List Report → Prop
  | _, [] => True
  | t, r::rs => M ≤ t ∧ High M (t-2*r.gains) rs

theorem high_length {rs : List Report} (h : Survive t rs c) (hi : High M t rs) :
    rs.length * M ≤ c + M := by
  induction h with
  | nil => simp
  | last => simp
  | @step r live cost rs _ ih =>
    simp only [High,Nat.add_sub_cancel_left] at hi
    cases rs with
    | nil => simp
    | cons x rs =>
      have e := ih hi.2
      have f : M ≤ live := hi.2.1
      rw [List.length_cons,Nat.add_mul,Nat.one_mul]
      omega

def levels (n : Nat) := 20 + 2 * bits n

theorem budget_bits (hn : 0 < n) :
    budget n (quota n) + 2 < 2 ^ levels n := by
  have h := bits_le hn
  have e : budget n (quota n) + 2 ≤ 2^20 * n^2 := by
    have a := Nat.mul_le_mul_right n (show quota n + 1 ≤ 513*n by unfold quota; omega)
    have b := Nat.mul_le_mul_left n hn
    unfold budget
    grind
  have a := bits_cover n
  have b := Nat.mul_lt_mul_of_lt_of_lt a a
  unfold levels
  rw [Nat.pow_add, Nat.mul_comm 2, Nat.pow_mul]
  apply Nat.lt_of_le_of_lt e
  apply Nat.mul_lt_mul_of_pos_left _ (by decide)
  rw [Nat.pow_two,Nat.pow_two]
  exact b

/-- Varying this allocation for the dyadic proof changes no physical
search, cost of a movement or term in `work`. -/
def tighten (p : Period D) : Period D :=
  {p with levels := bits (p.xs.length + 1),
          height := Nat.le_of_lt (Nat.lt_log2_self (n:=p.xs.length + 1))}

theorem tighten_work (n : Nat) (p : Period D) : (tighten p).work n = p.work n := rfl

/-- A movement in a high interval pays one rent unit per still-live
terminal. Each physical flip causes a charged observation there. -/
structure Inside (n : Nat) (a : Bill) (p : Period D) : Prop where
  initial : p.initial ≤ n
  high : High D.M p.initial p.xs
  price : p.cost ≤ a.rent
  flips : tally Report.flips p.xs ≤ a.up + a.down

theorem Inside.account (h : Inside n a p) (hn : 0 < n) (root : D.M^2 ≤ 4*n)
    (cap : a.spent ≤ budget n (quota n)) :
    (tighten p).account ≤ 2*a.spent + (5 + 4*levels n)*n := by
  have e := high_length p.moves h.high
  have o := D.large
  have len : p.xs.length ≤ p.cost + 1 := by
    have g : p.cost ≤ p.cost*D.M := by
      simpa using Nat.mul_le_mul_left p.cost (show 1 ≤ D.M from o)
    exact Nat.le_of_mul_le_mul_right (b:=p.cost+1) (by rw [Nat.add_mul,Nat.one_mul]; omega) o
  have b := h.price
  have d := h.flips
  have v := h.initial
  have time : (tighten p).levels ≤ levels n := by
    change bits (p.xs.length+1) ≤ levels n
    apply (Nat.log2_lt (by omega : p.xs.length + 1 ≠ 0)).mpr
    apply Nat.lt_of_le_of_lt _ (budget_bits hn)
    unfold Bill.spent at cap
    omega
  have sq := Nat.mul_le_mul time root
  have small : D.M ≤ 4*n := by
    rw [Nat.pow_two] at root
    have g := Nat.mul_le_mul_left D.M (show 1 ≤ D.M from o)
    omega
  change p.xs.length * D.M + (tighten p).levels * D.M^2 + p.initial + p.cost +
    tally Report.flips p.xs ≤ _
  rw [← Nat.mul_assoc (levels n) 4, Nat.mul_comm (levels n) 4] at sq
  rw [Nat.add_mul 5]
  unfold Bill.spent
  omega

/-- Each interval contributes at most one upper-band price period.
Intervals devoted entirely to other phases can be skipped. -/
inductive Covered (D : Data σ ρ) (n : Nat) : List Bill → List (Period D) → Prop where
  | nil : Covered D n [] []
  | skip {xs ps} (a) (tail : Covered D n xs ps) : Covered D n (a::xs) ps
  | use {a p xs ps} (part : Inside n a p) (tail : Covered D n xs ps) :
      Covered D n (a::xs) (p::ps)

theorem Covered.sum (h : Covered D n xs ps) (hn : 0 < n) (root : D.M^2 ≤ 4*n)
    (cap : (xs.map Bill.spent).sum ≤ budget n (quota n)) :
    ((ps.map tighten).map Period.account).sum ≤
      2 * (xs.map Bill.spent).sum + xs.length * ((5+4*levels n)*n) := by
  induction h with
  | nil => simp
  | skip a _ ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul] at *
    have := ih (by omega)
    omega
  | use h _ ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul] at *
    have e := ih (by omega)
    have f := h.account hn root (by omega)
    rw [Nat.add_mul 5] at f
    omega

def coeff (n : Nat) := 2048 * (quota n+1) + quota n * (5+4*levels n)

theorem coeff_le (n : Nat) : coeff n ≤ 600000 * (bits n)^2 := by
  have a := bits_pos n
  have e := Nat.mul_le_mul_left (bits n) (show 1 ≤ bits n from a)
  have x : 5 + 4 * levels n = 85 + 8 * bits n := by unfold levels; omega
  unfold coeff quota
  rw [x,Nat.pow_two,Nat.mul_add _ 85, Nat.mul_assoc 256 (bits n) (8 * bits n),
    Nat.mul_left_comm (bits n) 8]
  omega

theorem Covered.work (h : Covered D n xs ps) (hn : 0 < n)
    (size : n ≤ D.M^2) (root : D.M^2 ≤ 4*n)
    (len : xs.length ≤ quota n) (cap : (xs.map Bill.spent).sum ≤ budget n (quota n)) :
    (ps.map (Period.work n)).sum + n^2 + n*D.M*n ≤ (27*coeff n+2)*n^2*D.M := by
  have e := h.sum hn root cap
  have f := Nat.mul_le_mul_right ((5 + 4*levels n)*n) len
  have bound : ((ps.map tighten).map Period.account).sum ≤ coeff n * n := by
    unfold coeff
    unfold budget at cap
    grind
  have w := Period.upper_band _ size bound
  simpa only [List.map_map, Function.comp_def, tighten_work] using w

/-- The single bound for the normalized upper-band terms, with the
global account, terminal survival and level bounds all discharged. -/
theorem upper_band [DecidableEq T] [DecidableEq I] [Fintype I]
    {R : Finset T → Finset I → Prop} {b : I → Int} {x y : Snapshot T I}
    (hn : 0 < n) (dim : Fintype.card I ≤ n)
    (size : n ≤ D.M^2) (root : D.M^2 ≤ 4*n)
    (run : Snapshot.Periods R b x y xs) (cover : Covered D n xs ps)
    (len : xs.length ≤ quota n) (finish : Snapshot.Certified R b y)
    (comparator : ∃ u, R ∅ u ∧ x.cost b u ≤ x.potential b + (allowance n (quota n) : Int)) :
    (ps.map (Period.work n)).sum + n^2 + n*D.M*n ≤
      (27*coeff n+2)*n^2*D.M :=
  cover.work hn size root len (run.Z1 dim len finish comparator)

end FastLDMI.Scaling.Upper
