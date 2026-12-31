import NR53.WideLabRequestPair
import NR53.GroveRun

/-! Scalar reads of a support matrix and a first-column scan. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Masks
open Finset Matrix Skew Postorder.Split Contacts.Remap.Runs
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n m k b t j o p r q i : ℕ} {X Y : Type} {ι : Type*} {T U : ι → ℝ} {w : Ids}
  {f : Mem ℕ} {g : Mem Bool} {d : Table}
local notation "pt" => Postorder.Split.cut
variable {z : Sheet}
variable {a₀ : Raw}
open Agenda Pack
open Replace.Adaptive
variable {s : Script} {x y : Grid F}
variable {a : Raw} {F₀ : Mem (ℤ × ℤ)} {prices : Mem ℤ}
  {τ : Mem ℤ} {χ : Fin m → ℤ} {g₀ : Mem ℤ}
  {μ : Pack.Strip} {u : Mem ℕ} {δ : ℝ}
variable {Δ : Set (Fin m)} {e : Fin m ↪ Fin n} {idx : Mem ℕ} {κ ω : Replace.Packet F}
  {ξ : Fin n → ℤ} {Z : List (Fin m)} {A : Set (Fin n)} {x₀ : Upper (Fin m)}
  {V : Type} [Fintype V] [DecidableEq V] {j₁ : V → Fin m} {B : Base V n}
open Nested
variable {z₀ : Grid Bool} {h : Mem Bool} {z₁ : Grove}
  {u₀ u₁ : Assay F} {c₀ c₁ : Call F}

def work (b n : ℕ) := ((b:ℝ)+1)*(n+1)

theorem work_budget (b n : ℕ) : 1 ≤ work b n :=
  one_le_mul_of_one_le_of_one_le (by simp) (by simp)

theorem work_rows (b n : ℕ) : (b:ℝ)*(n+1) ≤ work b n :=
  mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

theorem work_grid (b n : ℕ) :
    (b:ℝ) ≤ work b n ∧ (n:ℝ) ≤ work b n ∧ (b:ℝ)*n ≤ work b n := by
  have q := box_le (Nat.succ_pos b) (Nat.succ_pos n) (Nat.le_succ b) (Nat.le_succ n)
    (show (((b+1:ℕ):ℝ))*((n+1:ℕ):ℝ) ≤ work b n by simp [work])
  exact q

theorem Assay.work_le (u : Assay F) (h : 2 ≤ δ) :
    work u.count u.size ≤ u.batch.bill δ := by
  apply le_trans _ (u.batch.overhead_le h)
  change work u.count u.size ≤ ((u.count:ℝ)+1)*(u.size+u.count+1)
  unfold work
  gcongr
  exact le_add_of_nonneg_right (Nat.cast_nonneg _)

/-! Each support row uses at most one scalar read from the old mask per mapped axis. -/
theorem Assay.paid_land (a : ι → Assay F) :
    Paid F a (fun i => (a i).land) (fun i => work (a i).count (a i).size) := by
  let x := Fixed.var (F:=F) (X:=Assay F)
  let y := Fixed.var (F:=F) (X:=Assay F × ℕ)
  let r := Fixed.var (F:=F) (X:=(Assay F × ℕ) × ℕ)
  let j := r.fst.fst.snd.fst.snd.fst.get r.snd
  let u := fun i => ((a i).size:ℝ)+1
  let b : Budget (fun i => work (a i).count (a i).size) := fun _ => work_budget _ _
  refine Paid.tabulate (n:=fun i => (a i).count) (base:=fun _ _ => false)
    (f:=fun i k => tab false (a i).size (fun t => decide ((a i).src t < (a i).width) &&
      (a i).zone k ((a i).src t))) (U:=u) b (fun _ => by simp [u]) 1
    (fun i => by simpa [u] using work_rows (a i).count (a i).size) (x.fst.fst.paid a b)
    ((Fixed.bit false).empty.paid a b) ?_
  exact y.fst.fst.snd.snd.payTab (.bit false)
    ((j.lt r.fst.fst.fst.snd.fst).both ((r.fst.fst.snd.fst.fst.get r.fst.snd).get j)) _
    (fun _ => by simp [u]) (fun _ => le_add_of_nonneg_right zero_le_one)

/-! The first active address of each lifted row is obtained by scalar enumeration. -/
theorem Assay.paid_pins (a : ι → Assay F) :
    Paid F (fun i => (a i,(a i).land)) (fun i => (a i).batch.pin)
      (fun i => work (a i).count (a i).size) := by
  let X := Assay F × Grid Bool
  let x := Fixed.var (F:=F) (X:=X)
  let y := Fixed.var (F:=F) (X:=X × ℕ)
  let z := Fixed.var (F:=F) (X:=(X × ℕ) × ℕ)
  let u := fun i => ((a i).size:ℝ)+1
  let b : Budget (fun i => work (a i).count (a i).size) := fun _ => work_budget _ _
  let n := fun i => (a i).count
  let w := fun j : NR53.Tick n => ((a j.1,(a j.1).land),j.2.val)
  have t : Budget (fun j : NR53.Tick n => u j.1) := fun _ => by simp [u]
  have v := y.fst.fst.fst.snd.snd.enumerate
    ((z.fst.fst.snd.get z.fst.snd).get z.snd) w t (fun _ => le_add_of_nonneg_right zero_le_one)
  refine Paid.tabulate (n:=n) (base:=fun _ => 0)
    (f:=fun i k => firstTrue (a i).size ((a i).land k)) (U:=u) b (fun _ => by simp [u]) 1
    (fun i => by simpa [u,n] using work_rows (a i).count (a i).size)
    (x.fst.fst.fst.paid _ b) ((Fixed.num 0).paid _ b) ?_
  exact v.snd.thenFixed (Fixed.var.get (.num 0)) t

/-! Assembly of the input to the laminar kernel routine. -/
theorem Assay.paid_query (a : ι → Assay F) :
    Paid F a (fun i => (a i).query) (fun i => work (a i).count (a i).size) := by
  let b : Budget (fun i => work (a i).count (a i).size) := fun _ => work_budget _ _
  have e := Paid.input (F:=F) (a:=a) (T:=fun i => work (a i).count (a i).size)
  have l := paid_land (F:=F) a
  have v := (e.pair l).seq (paid_pins a)
  exact ((e.fst.fst.pair e.fst.snd.snd).pair
    (v.pair (l.pair e.snd.snd.fst))).pair e.snd.snd.snd

theorem Assay.paid_restrict (a : ι → Assay F × Grid F) :
    Paid F a (fun i => (a i).1.restrict (a i).2) (fun i => work (a i).1.count (a i).1.width) := by
  let x := Fixed.var (F:=F) (X:=Assay F × Grid F)
  let y := Fixed.var (F:=F) (X:=((Assay F × Grid F) × ℕ) × ℕ)
  let u := y.fst.fst.fst.snd.fst
  let v := (u.fst.get y.fst.snd).get y.snd
  let j := u.snd.snd.get y.snd
  exact x.fst.fst.fst.payRect x.fst.fst.snd.fst
    (v.branch ((y.fst.fst.snd.get y.fst.snd).get j) (.lit 0)) a
    (fun _ => work_budget _ _) (fun _ => work_grid _ _)

theorem Assay.Ready.small (u : u₀.Ready e) : u₀.width ≤ u₀.size := by
  rw [u.current,u.extended]
  simpa using Fintype.card_le_of_embedding e

end NR53.Wedge.Spin.Deferred.Ledger.Masks
