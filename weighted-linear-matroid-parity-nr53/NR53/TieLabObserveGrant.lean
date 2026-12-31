import NR53.TieLabObserveResult
import NR53.SparsePressControl

/-! Derive both licenses directly from a returned local stack, for the job on the newly trimmed packet. -/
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

def stack (n : ℕ) (z : Cabinet F) :=
  Gauge.fresh (record (Uncut.thin z)) (leafPrice n (Uncut.thin z))

def request (n a : ℕ) (w : Reduce.Peel.State F) : Operand F :=
  (Retie.lit n a,Retie.job n w.1 w.2.2)

structure Allowed (n a : ℕ) (z : Cabinet F) (w : Reduce.Peel.State F) : Prop where
  valid : ValidInput (Retie.lit n a) (Retie.job n w.1 w.2.2) []
  uses : Balance.Uses n (Retie.job n w.1 w.2.2).1 (Uncut.thin z).2
  bound : Bounded (Uncut.thin z).2 n (Roll.depth (Roll.layer z))

theorem Source.grant [NeZero n] (s : Source n a z)
    (out : Outbook τ q a K W P color (Uncut.thin z)) : Allowed n a z (stack n z) := by
  obtain ⟨β,D,M,e⟩ := out
  obtain ⟨J,w⟩ := e.book
  obtain ⟨γ,h⟩ := Gauge.trimmed w (Refill.odd _ _)
    (fees:=padAxes (leafPrice n (Uncut.thin z)) 0) (fun i => (pad_axis _ _ i).symm) e.toll
  have h₀ : record (Uncut.thin z) = Collect.extract (Roll.layer z) :=
    Collect.Splitter.strip_extract (Roll.layer z)
  have t : Reduce.Peel.Trace n (Collect.extract (Roll.layer z)) (stack n z).1 :=
    h₀ ▸ show Reduce.Peel.Trace n (record (Uncut.thin z)) (stack n z).1 from h.trace
  have pad : Reduce.Peel.Padded n (record (Uncut.thin z)) := h₀.symm ▸ s.padding
  have v : Reduce.Peel.Padded n (stack n z).1 := pad.pack.finish _
  refine ⟨Retie.valid h.book e.rows (fun i => rfl) e.signs (s.compact t) v,?_,?_⟩
  · obtain ⟨xs,y,g⟩ := s.usage t
    exact ⟨xs,y,g⟩
  intro i b
  let y := Roll.layer z
  let j : Fin y.1.1.1 := ⟨i,b.trans_eq s.rapid.size.symm⟩
  rw [Roll.depth,totalN]
  exact single_le_sum (f:=fun i : Fin y.1.1.1 => (y.2.2 i.val).2.1)
    (fun i _ => Nat.zero_le _) (mem_univ j)

end NR53.Repair.Actual.Observed
