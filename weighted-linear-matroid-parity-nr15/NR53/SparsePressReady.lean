import NR53.PageSparseBare
import NR53.PressBudget

/-! The plate history used by the sparse program is the history already in the input state. Its depth and the changed axes are proof parameters only. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restart
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Tableau F}
  {C B : Matrix (Fin n) (Fin n) F} {H D₀ : Form F (Fin n → F)}
  {f g : Fin n → Fin n} {π s q t : Fin n → ℤ}
  {P₀ Q₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
  {G R₀ : Fin n → FamilyOut F (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}

variable {z : Depot F} {d₀ : Packing.IndexStack F} {a : Layout p S n}
open Phase
variable {y : ArchiveOut F}
variable {m₀ : Bool} {t : Replace.Packet F}
open Postorder
variable {D Y : Postorder.Job F} {g₀ : Fin n ≃ Fin D.width} {u₀ : Fin n ≃ Fin Y.width}
  {Z W : List (Fin n)} {cut len : ℕ → ℕ} {lag : Grid ℤ}
open Postorder.Split
variable {ι : Type*} {δ : ℝ} {Y₀ : Sheet F}

open Pages.Compressed Phys.Reader.Collect.Balance

def ceiling (y : Sheet F) := Roll.depth (unroll y.1)

def Backed (y : Sheet F) :=
  let D := compileJob (normInput y)
  PressOK y ∧ Uses D.width D.1 y.1.2 ∧ Pages.Compressed.Bounded y.1.2 D.width (ceiling y)

def clearPacket (b : Replace.Packet F) : Replace.Packet F :=
  (b.1,b.2.1,fun _ _ => 0)

def sparseInput (y : Sheet F) : ArchiveIn F :=
  ((normInput y).1,clearPacket (normInput y).2)

theorem given_bound (g : runsReady z) (i : ℕ) (w : i < z.1.1.1.1.1) :
    (z.2 i).2.1 ≤ Roll.depth (unroll z) := by
  let t := unroll z
  have y : i < t.1.1.1 := w.trans_eq g.size.symm
  rw [Roll.depth,totalN]
  let j : Fin t.1.1.1 := ⟨i,y⟩
  exact single_le_sum (f:=fun i : Fin t.1.1.1 => (t.2.2 i.val).2.1)
    (fun i _ => Nat.zero_le _) (mem_univ j)

set_option maxHeartbeats 1600000 in
theorem backed (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (b₀ : anchored z) (c : Masks u K T) (e : Tight A w L J S K T)
    (s₀ : Rounds.Summed z) : Backed (sheet r p z v l u x) := by
  have g := a₀.reader_ready s₀
  obtain ⟨τ,q,_⟩ := normalized_license a₀ c e
  have h := (original_color a₀ b₀).1
  have b := Phys.Reader.Collect.Balance.keep g h q.2.2.2.1
  refine ⟨pressOK a₀ b₀ c e,?_,given_bound g⟩
  exact b

end NR53.Branched.Restart
