import NR53.InitLabPeriodWave
import NR53.WideLabSurveyStock

/-! The same compact packet addresses the sparse input for the physical update and the interpretation of the upper tree. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Module Skew Skew.Hubs Front Phys Wedge Wedge.Recover Wedge.Spin
open Phys.Reader Phys.Reader.Collect Phys.Roll Spin.Deferred
open scoped Classical
variable {F E G U : Type} [Field F] [DecidableEq F] [DecidableEq E]
  {n m t e : ℕ} {L M S T : Set (Fin n)} {j i k : Fin n}
  {s p π : Fin n → ℤ} {J K : Finset E}
  {A A' : Tagged F (Fin n) (Fin (m+n))} {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
  {P P' : FamilyOut F (Fin n)} {B : Plate F n}
  {a root : Fin n → Fin n} {α β : Spin.Structure (Fin n)} {γ : Fin n → Bool}
  {c : Stock F} {t₁ : Palette n m} {u g : Fin n → Pile F}
  {C D : Matrix (Fin n) (Fin n) F} {f f' : Fin n → Fin n → F}
  {z : Layer F} {b₀ b₁ b₂ : Replace.Packet F}
  {X Y : Upper (Fin n)}
local notation "V" => Fin n → F
local notation "W" => Ext F (Fin n → F)
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {x y : Ext F (Fin n → F)}
    {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
variable {w : Casting n m}
open Spin.Fold Spin.Deferred.Mixed
variable {μ : Fin n → Fin n} {xs ys : List (Slip F (Fin n))} {π' : Fin n → ℤ}
  {κ κ' : Replace.Packet F} {fees : Mem ℤ} {M : Mem (Pile F)}
open Repair Actual.Gauge
variable {R : Reduce.Peel.State F} {mp : Mem (ℕ × F × F)}
open Repair.Actual Repair.Actual.Observed Phys.Reader.Collect.Splitter
variable {x₀ : Cabinet F} {I : Type*} {T₀ : I → ℝ}
   {α₀ : ℕ} {r : Fin n → Bool}
open Branched.UpperFile
variable {board : Flip.Board F} {flags : (Mem ℕ × Mem Bool) × Mem Bool × Mem Bool}
  {Δ : Set (Fin n)} {singles : List (Fin n)} {H N d : ℕ}

section
open Phys.Reader.Collect.Balance Postorder.Split

theorem ready_stock
    (b : Flip.Encodes board C (rowBits n α₀))
    (s₀ : Observed.Source n α₀ x₀)
    (tr : Reduce.Peel.Trace n (extract (Roll.layer x₀)) (Observed.stack n x₀).1)
    (sz : (Observed.stack n x₀).1.1 ≤ 10*n)
    (size : n ≤ N) (dim : 0 < H) (high : H ≤ N)
    (rank : Fintype.card {i // rowBits n α₀ i = true} ≤ H)
    (depth : logFactor d ≤ 8*logFactor (200*N))
    (len : ∀ i : Fin n, (piles n x₀ i).2.1 ≤ d) (flags : WaveFlags) :
    Wave.Stock (waveAt n board (Observed.stack n x₀) flags)
      (rowBits n α₀) (Uncut.thin x₀).2 d H N := by
  have h : Bands.Compact n board.2.1 (Observed.stack n x₀).1 := by
    have k := s₀.compact tr
    rw [Bands.Compact,Retie.lit_bits] at k
    rw [Bands.Compact,show Bands.colors n board.2.1 = rowBits n α₀ from funext b.color]
    exact k
  have pad : Reduce.Peel.Padded n (Actual.record (Uncut.thin x₀)) := by
    rw [show Actual.record (Uncut.thin x₀) = extract (Roll.layer x₀)
      from strip_extract (Roll.layer x₀)]
    exact s₀.padding
  have v : Reduce.Peel.Padded n (Observed.stack n x₀).1 := pad.pack.finish _
  refine ⟨dim,high,size,rank,show (Observed.stack n x₀).1.1 ≤ 100*N by omega,depth,
    ?_,v,?_,?_⟩
  · obtain ⟨L,xs,x,c,t⟩ := h
    exact ⟨L,xs,x,c,t⟩
  · obtain ⟨xs,y,z⟩ := s₀.usage tr
    exact ⟨xs,y,z⟩
  intro i t
  exact len ⟨i,t⟩

theorem bounded_by_total (s₀ : Observed.Source n α₀ x₀) :
    ∀ i : Fin n, (piles n x₀ i).2.1 ≤ Roll.depth (Roll.layer x₀) := by
  intro i
  let z := Roll.layer x₀
  let j : Fin z.1.1.1 := ⟨i.val,i.isLt.trans_eq s₀.rapid.size.symm⟩
  rw [Roll.depth,totalN]
  exact single_le_sum (f:=fun i : Fin z.1.1.1 => (z.2.2 i.val).2.1)
    (fun i _ => Nat.zero_le _) (mem_univ j)

end

/-! The compact reader, fee reconstruction and sparse row writer are paid in the same run. -/
abbrev Departure (F : Type) := (Stock F × Cabinet F) × Flip.Board F × WaveFlags

def shipping (n : ℕ) (x : Departure F) :=
  let z := x.1.1.strip x.1.2
  (waveAt n x.2.1 (Observed.stack n z) x.2.2).inHand (Uncut.thin z).2

def packedCount (n : ℕ) (z : Cabinet F) :=
  (Reduce.pack n (Actual.record (Uncut.thin z))).1

theorem paid_shipping (x : I → Departure F) (d : I → ℕ)
    (b : Budget T₀)
    (src : ∀ i, Observed.Source (x i).1.1.1.1.1 (x i).1.2.1.1.1.1.1.2
      ((x i).1.1.strip (x i).1.2))
    (l : ∀ i, ∀ j < (x i).1.1.1.1.1, (x i).1.1.virtual j = true →
      ((x i).1.2.2 j).2.1 ≤ d i)
    (h : ∀ i, ((x i).1.1.1.1.1:ℝ) * ((d i+1:ℕ):ℝ) ≤ T₀ i)
    (a : ∀ i, Reduce.Peel.area (x i).2.1 ≤ T₀ i)
    (r : ∀ i, readerFee (Roll.layer ((x i).1.1.strip (x i).1.2)) ≤ T₀ i)
    (g : ∀ i, (packedCount (x i).1.1.1.1.1 ((x i).1.1.strip (x i).1.2):ℝ) ≤ T₀ i) :
    Paid F (fun i => (((x i).1.1,Uncut.thin (x i).1.2),(x i).2))
      (fun i => shipping (x i).1.1.1.1.1 (x i)) T₀ := by
  let w := fun i => ((x i).1.1,Uncut.thin (x i).1.2)
  let n := fun i => (x i).1.1.1.1.1
  have v : ∀ i, (n i:ℝ) ≤ T₀ i := fun i =>
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.mpr
      (Nat.succ_pos (d i)))).trans (h i)
  have y := Paid.input (F:=F) (a:=fun i => (w i,(x i).2)) (T:=T₀)
  have u := y.fst.seq ((Stock.pay_strip w d b l h).congr
    (fun i => Stock.strip_thin (x i).1.1 (x i).1.2))
  have k := u.seq (Observed.paid_trim src b r v g)
  have f := (y.snd.fst.pair k.snd.fst).seq ((Reduce.Peel.paid_output _).mono a)
  exact ((((y.fst.fst.fst.fst.fst.pair f.snd).pair k.snd.snd).pair k.fst).pair
    y.snd.snd).pair u.snd

end NR53.Branched.Rescan.Period
