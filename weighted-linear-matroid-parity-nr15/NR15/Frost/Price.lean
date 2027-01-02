import NR15.Frost.Grid
import NR53.PaidSplit
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Frost

open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide NR15.Ridge
variable {F : Type} [Field F] [DecidableEq F] {n k l m : ℕ}
  {U H Y : Type} [Fintype U] [Fintype H] {B : Family F (Fin n) U} {A : Hubs B H}
  {P : H → FamilyOut F (Fin n)} {q : Fin n → Y}
  {z z' : Cabinet F} {f : Mem Bool} {i j : Fin n}
  {ι : Type*} {price : ι → ℝ}
open Matrix
variable {X : Type} {τ : Reprice.Task X n} {R T : ℕ} {v v' : Grid F}
  {r : NR53.Repair.Actual.Middle.Layer F n} {e : NR53.Repair.Actual.Middle.Segment} {x : Fin n → F}
  {K C D G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {a c : Deck F n} {b : ℕ} {d t o : ℕ} {u y : Fin n → F} {i₀ : Fin n}
  {p s : Fin n → ℤ} {L : Set (Fin n)} {h h' : Fin n → Pile F} {P₀ : FamilyOut F (Fin n)}
  {l₀ : List (Cabinet F)}

open Classical
variable {ρ ρ' : Fin n → ℕ} {g g' : Fin n → Fin n} {i' j' : Fin n}
  {Q : Matrix (Fin n) (Fin n) F} {D₀ : Plate F n}
  {u₀ u₁ : Fin n → Fin n → F}
  {w : Look A z P}
open NR53.Phys.Uncut
variable {a₀ a₁ : Pile F} {d₀ : Mem ℕ} {f' : Mem Bool} {m₀ m₁ : Mid F}

theorem fixed_size : Fixed F (size (F:=F)) := by unfold size; circuit

theorem pay_line (s : ι → RowBook F × ℕ) :
    Paid F s (fun i => line (s i).1 (s i).2)
      (fun i => ((priceAt (s i).1 (s i).2 + 1:ℕ):ℝ)) := by
  let y := fun i => select (s i).1 (s i).2
  let T := fun i => ((priceAt (s i).1 (s i).2 + 1:ℕ):ℝ)
  have u : Budget T := fun _ => Nat.one_le_cast.mpr (Nat.succ_pos _)
  apply Paid.split (p:=y) u (fixed_select.paid _ u)
  · have h (i : {i // y i = true}) : (size (s i).1:ℝ) ≤ T i := by
      apply Nat.cast_le.mpr
      have a : opening (s i).1 (s i).2 = true := (Bool.and_eq_true _ _ |>.mp i.property).1
      rw [priceAt,ite_eq_left a]
      omega
    have r : Fixed F (fun y : RowBook F × ℕ => size y.1) := by unfold size; circuit
    exact (r.payTab (.lit 0) fixed_unroll
      (fun i : {i // y i = true} => s i) (fun i => u i) h).congr
      fun i => by dsimp only; rw [line,ite_eq_left i.property]
  have g := Fixed.var (X:=RowBook F × ℕ) (F:=F)
  exact ((g.fst.snd.snd.get g.snd).paid (fun i : {i // y i ≠ true} => s i) (fun i => u i)).congr
    fun i => by rw [line,ite_eq_right i.property]

theorem pay_renew (s : ι → RowBook F) :
    Paid F s (fun i => renew (s i)) (fun i => (cost (s i):ℝ)) := by
  have t : Budget (fun i => (cost (s i):ℝ)) := fun _ => Nat.one_le_cast.mpr (Nat.succ_pos _)
  have a := fixed_size.payTab (.num 0) fixed_cut s t (fun _ =>
    Nat.cast_le.mpr ((Nat.le_add_left _ _).trans (Nat.le_succ _)))
  refine a.pair (Paid.sumTab (n:=fun i => size (s i)) (f:=fun i => line (s i))
    (U:=fun i j => ((priceAt (s i) j+1:ℕ):ℝ)) t
    (fun _ _ _ => Nat.one_le_cast.mpr (Nat.succ_pos _)) 1 ?_
    (fixed_size.paid _ t) ((Fixed.lit 0).empty.paid _ t) (pay_line _))
  intro i
  rw [cost,Fin.sum_univ_eq_sum_range (priceAt _),Nat.cast_one,one_mul,← Nat.cast_sum]
  apply Nat.cast_le.mpr
  rw [Finset.sum_add_distrib]
  simp

theorem invoice (z : Cabinet F) (d₀ : Mem ℕ) (v : Grid F) (f : Mem Bool) :
    cost (Front.climb z,d₀,v) ≤ Dawn.fee z f := by
  have x : (∑ i : Fin (Repair.printed z).1.1, priceAt (Front.climb z,d₀,v) i.val) =
      Dawn.openingWork z := by
    apply Finset.sum_congr rfl
    intro i _
    unfold priceAt
    refine if_congr ?_ rfl rfl
    rw [opening,Bool.and_eq_true,decide_eq_true_iff];rfl
  have b := Dawn.rate z f
  unfold cost Dawn.fee
  change (∑ i : Fin (Repair.printed z).1.1, priceAt (Front.climb z,d₀,v) i.val) +
    (Repair.printed z).1.1 + 1 ≤ _
  omega


end NR15.Frost
