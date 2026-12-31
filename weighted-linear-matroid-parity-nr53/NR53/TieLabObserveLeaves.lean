import NR53.TieLabObserveGrant
import NR53.WindowCash

/-! The signed initial leaf fees of the interval are read from the projected stack in a linear scalar scan. -/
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

def depot (z : Cabinet F) : Depot F := ((z.1.1.1,fun _ => 0),z.2)

theorem fixed_depot : Fixed F (depot (F:=F)) := by
  have x := Fixed.var (F:=F) (X:=Cabinet F)
  exact (x.fst.fst.fst.pair (Fixed.num 0).empty).pair x.snd

theorem Source.count (s : Source n a z) : Window.axes (depot (Uncut.thin z)) = n :=
  congrArg Prod.fst s.size

theorem Source.cash (s : Source n a z) :
    Window.leaf (depot (Uncut.thin z)) = padAxes (leafPrice n (Uncut.thin z)) 0 := by
  have t : Rounds.Summed (depot z) := by
    intro i h
    have e : i < n := h.trans_eq s.count
    exact s.rapid.sums ⟨i,e⟩
  have k := Window.leaf_exact t
  change Quotes.Exact (Window.axes (depot (Uncut.thin z))) (Branched.start (depot z) 0)
    (Window.leaf (depot (Uncut.thin z))) at k
  rw [s.count] at k
  funext i
  by_cases h : i < n
  · rw [padAxes,dite_eq_left h]
    exact k ⟨i,h⟩
  rw [padAxes,dite_eq_right h,Window.leaf,s.count,tab_out _ _ (le_of_not_gt h)]

theorem paid_cash (s : ∀ i, Source (n₀ i) (a₀ i) (Z i))
    (b : Budget time) (d : ∀ i, (n₀ i:ℝ) ≤ time i) :
    Paid F (fun i => Uncut.thin (Z i))
      (fun i => padAxes (leafPrice (n₀ i) (Uncut.thin (Z i))) 0) time := by
  exact ((fixed_depot.paid _ b).seq
    (Window.paid_leaf _ b (fun i => by rw [(s i).count];exact d i))).congr fun i => (s i).cash

/-! The projected compact reader and the pair peel require neither old postorder columns nor any dense contact tables. -/
set_option maxHeartbeats 1100000 in
theorem paid_compact (s : ∀ i, Source (n₀ i) (a₀ i) (Z i))
    (b : Budget time) (d : ∀ i, readerFee (Roll.layer (Z i)) ≤ time i) :
    Paid F (fun i => Uncut.thin (Z i))
      (fun i => compact (n₀ i) (Reduce.pack (n₀ i) (record (Uncut.thin (Z i))))) time := by
  let a := fun i => Roll.layer (Z i)
  have e (i) : Rapid.Good (a i).1.1.1 (a i) := by
    rw [show (a i).1.1.1 = n₀ i from (s i).rapid.size];exact (s i).rapid
  have f : Fixed F (fun z : Cabinet F => Roll.layer z) := by
    have c := Fixed.var (F:=F) (X:=Cabinet F)
    exact c.fst.fst.fst.fst.pair (c.fst.fst.fst.snd.pair c.snd)
  have h : Paid F (fun i => Uncut.thin (Z i)) (fun i => Rapid.stripLayer (a i)) time :=
    f.paid (fun i => Uncut.thin (Z i)) b
  refine (h.seq ((opening_stripped a e).mono d)).congr ?_
  intro i
  have p : record (Uncut.thin (Z i)) = Collect.extract (a i) :=
    strip_extract (Roll.layer (Z i))
  rw [show (a i).1.1.1 = n₀ i from (s i).rapid.size,p]

theorem paid_trim (s : ∀ i, Source (n₀ i) (a₀ i) (Z i))
    (b : Budget time) (d : ∀ i, readerFee (Roll.layer (Z i)) ≤ time i)
    (l : ∀ i, (n₀ i:ℝ) ≤ time i)
    (m : ∀ i, ((Reduce.pack (n₀ i) (record (Uncut.thin (Z i)))).1:ℝ) ≤ time i) :
    Paid F (fun i => Uncut.thin (Z i))
      (fun i => Reduce.Peel.projected (stack (n₀ i) (Z i))) time := by
  have e := Paid.input (F:=F) (a:=fun i => Uncut.thin (Z i)) (T:=time)
  have u := e.fst.fst.fst.fst.fst.fst.congr (fun i => (s i).count)
  exact (u.pair ((paid_compact s b d).pair (paid_cash s b l))).seq
    (Reduce.Peel.paid_projection _ _ _ b m)

end NR53.Repair.Actual.Observed
