import NR53.TieLabObserveEntry
import NR53.WalkRank
import NR53.SparsePressEvents

/-! Heights are charged only logarithmically. The number of maximal runs increases by at most eight per axis on average over a whole traversal. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Observed
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical
variable {F U H : Type} [Field F] {n : ℕ} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {P₀ : H → FamilyOut F (Fin n)}
  {d P Q : Fin n → ℤ} {t u α : ℤ} {K C D G J R : Matrix (Fin n) (Fin n) F}
  {x : Fin n → F} [DecidableEq F] {z z' : Cabinet F}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)} {root : Fin n → Fin n}
variable {V : Type} [Fintype V] {s : Fin n} {color : Fin n → Bool}
  {times : V → ℤ} {f : V → Fin n → F}
open Wedge.Spin Phys.Reader
variable {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {r : Bool} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ : Form F (Fin n → F)}
open Phys.Reader.Collect Roll
open Branched
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ}
  {labels : Mem ℕ} {fees : Mem ℤ} {c : Mem F} {l : ℕ} {grid : Grid F}
  {ans : Cabinet F × Grid F} {base : Mem ℕ} {y : Roll.Layer F}
  {κ' : Replace.Packet F} {M₀ : Mem (Pile F)} {β' : Spin.Structure (Fin n)}
open Postorder.Split.Pages Postorder.Split.Pages.Compressed Collect.Splitter
variable {Y : Type} {q : Fin n → Y} {ι : Type*} {δ : ℝ} {time : ι → ℝ}
  {n₀ a₀ b₀ : ι → ℕ} {Z : ι → Cabinet F} {Z₀ : ι → Reduce.Peel.State F}
  {zp : Reduce.Peel.State F} {Y₀ : ι → Roll.Layer F}
open Wedge.Spin.Fold
variable {xs : List (Slip F (Fin n))} {b : Slip F (Fin n)}
  {y₀ : Refill.File F} {z₀ : Cabinet F}

def stock (n : ℕ) := n*(10*n+((n+1)*n+n))

structure Enough (n : ℕ) (z : Cabinet F) : Prop where
  funds : Collect.funds n (Roll.layer z) ≤ 19*n
  height : Roll.depth (Roll.layer z) ≤ stock n

theorem enough (s : Uncut.Extra.Prepared n z (grid,base)) (h : Size n z) :
    Enough n (conclude z) := by
  obtain ⟨U,H,i,D,R,P,A,b,C,M,t,_⟩ := s
  let _ : Fintype H := Fintype.ofSurjective R.ofAxis (fun k => ⟨R.hub k,R.own k⟩)
  have j := Front.walk t
  refine ⟨(funds_runs _ _).trans ?_,?_⟩
  · have u := j.runs_bound
    have a := (runs_mass _ _).trans h.count
    omega
  rw [Roll.depth,totalN,show (Roll.layer (conclude z)).1.1.1 = n from
    (congrArg Prod.fst j.finished.2.2).trans t.root.data.length]
  have c (i : Fin n) (_ : i ∈ univ) :
      ((Roll.layer (conclude z)).2.2 i.val).2.1 ≤ 10*n+((n+1)*n+n) :=
    (j.height i).trans (Nat.add_le_add_right (h.height i) _)
  exact (sum_le_sum c).trans_eq (by simp [stock])

/-! A fourth-power bound for the terminal total height keeps the binary searches logarithmic independently of the price horizon. -/
theorem log_bound {d : ℕ} (h : d+2 ≤ (n+2)^4) : logFactor d ≤ 8*logFactor n := by
  have p : n+2 < 2^(logFactor n+1) := Nat.lt_pow_succ_log_self (by decide) _
  have t := Nat.pow_lt_pow_left p (by decide : (4:ℕ) ≠ 0)
  rw [← pow_mul] at t
  have m : logFactor d < (logFactor n+1)*4 :=
    Nat.log_lt_of_lt_pow (by omega) (h.trans_lt t)
  have := logFactor_pos n
  omega

theorem stock_le (n : ℕ) : logFactor (stock n) ≤ 8*logFactor n := by
  apply log_bound
  unfold stock
  nlinarith [Nat.zero_le (n^4),Nat.zero_le (n^3),Nat.zero_le (n^2)]

theorem top_le (n : ℕ) : logFactor (10*n) ≤ 8*logFactor n := by
  apply log_bound
  nlinarith [Nat.zero_le (n^4),Nat.zero_le (n^3),Nat.zero_le (n^2)]

theorem Enough.actors (g : Enough n z) (s : Source n a z) :
    (Rapid.extract (Roll.layer z)).1 ≤ 152*n*logFactor n := by
  have e := s.rapid.cost (Roll.depth (Roll.layer z)+1) (Collect.start (Roll.layer z))
  have b := (logFactor_mono g.height).trans (stock_le n)
  have f : Rapid.units n (Roll.layer z) ≤ 152*n*logFactor n :=
    (min_le_right _ _).trans ((Nat.mul_le_mul g.funds b).trans_eq (by ring))
  exact e.1.trans ((zero_add _).trans_le f)

theorem Enough.packed (g : Enough n z) (s : Source n a z) :
    (Reduce.pack n (record (Uncut.thin z))).1 ≤ 152*n*logFactor n := by
  rw [show record (Uncut.thin z) = Collect.extract (Roll.layer z) from
    strip_extract (Roll.layer z),← s.rapid.same]
  exact (Reduce.count _ _).trans (g.actors s)

theorem Enough.events (g : Enough n z) (s : Source n a z) (u : a ≤ n) :
    eventCount (Roll.layer z) ≤ n*(2*a+2) + 2*(152*n*logFactor n) := by
  have x : Organized (Bands.colors n (Retie.lit n a)) (Collect.extract (Roll.layer z)) := by
    rw [Retie.lit_bits]
    exact s.organized
  have b := Traffic.total_events (lit:=Retie.lit n a) s.rapid x
  rw [row_count u] at b
  rw [eventCount,s.rapid.size]
  exact b.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (g.actors s)) _)

end NR53.Repair.Actual.Observed
