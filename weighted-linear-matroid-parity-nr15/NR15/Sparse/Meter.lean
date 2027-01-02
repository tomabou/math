import NR15.Sparse.Tariff

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Shuttle

open NR53 Matrix Finset Module NR53.Wedge NR53.Skew Spin Spin.Deferred
open NR53.Branched Spin.Deferred.Ledger Wedge.Recover
open Spin.Deferred.Circuit
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y : Type}
  {m n r k j o i h : ℕ} {T U : I → ℝ} {a : I → X}
  {V : Type} [Fintype V] [DecidableEq V] {g : V} {B : Base V n} {D : V → Act F n}
  {e : Fin m ↪ Fin n} {H : Form F (Fin m → F)} {σ : Fin m → Bool}
  {l : List V} {d : Desk F} {b : Flip.Board F} {x : Flank F}

structure Fit (x : Flank F) (n r j : ℕ) : Prop where
  panel : Panel x.desk n r j
  width : x.source.1 = span n
  height : x.list.1 ≤ r

variable {N R J : I → ℕ}

theorem paid_second (a : I → Refinement F) (g : ∀ i, Fit (a i).1 (N i) (R i) (J i)) :
    Paid F a (fun i => second (a i)) (fun i => rate (N i) (R i) (J i)) := by
  let u := fun i => (a i).1.list.1
  let v := fun i => (a i).1.source.1
  have b : Budget (fun i => rate (N i) (R i) (J i)) := fun _ => one ..
  have c : Budget (fun i => (J i:ℝ)+1) := fun _ => by simp
  refine rows (m:=v) (n:=u)
    (f:=fun i k l => swing (a i).1.desk l ((a i).2 k)) b c
    (fun i => ?_) Paid.input.fst.snd.fst
    ⟨_,(Fixed.var (X:=Refinement F)).fst.fst.snd.fst,fun _ => rfl⟩ ?_
  · unfold v;rw [(g i).width];exact room (g i).height _ _
  let y := Fixed.var (F:=F) (X:=(Refinement F × ℕ) × ℕ)
  let z := Fixed.var (F:=F) (X:=((Refinement F × ℕ) × ℕ) × ℕ)
  refine pay_swing y.fst.fst.fst.fst.fst y.snd
    ((z.fst.fst.fst.snd.get z.fst.fst.snd).get z.snd)
    (fun s : Tick (fun q : Tick u => v q.1) => ((a s.1.1,s.1.2.val),s.2.val))
    (fun i => c i.1.1) ?_
  intro i
  exact (Nat.cast_le.mpr ((g i.1.1).panel.count _ (i.2.isLt.trans_eq (g i.1.1).width))).trans
    (le_add_of_nonneg_right zero_le_one)

theorem paid_first (a : I → Flank F) (g : ∀ i, Fit (a i) (N i) (R i) (J i))
    (p : ∀ i k, k < (a i).list.1 → (a i).list.2 k < span (N i)) :
    Paid F a (fun i => first (a i)) (fun i => rate (N i) (R i) (J i)) := by
  let u := fun i => (a i).list.1
  let v := fun i => (a i).source.1
  have b : Budget (fun i => rate (N i) (R i) (J i)) := fun _ => one ..
  have c : Budget (fun i => (J i:ℝ)+1) := fun _ => by simp
  refine rows (m:=v) (n:=u) (f:=fun i k l =>
    swing (a i).desk ((a i).list.2 k) (fun m => Flip.cell (a i).source m l)) b c
    (fun i => ?_) Paid.input.snd.fst
    ⟨_,(Fixed.var (X:=Flank F)).fst.snd.fst,fun _ => rfl⟩ ?_
  · unfold v;rw [(g i).width];exact room (g i).height _ _
  let y := Fixed.var (F:=F) (X:=(Flank F × ℕ) × ℕ)
  let z := Fixed.var (F:=F) (X:=((Flank F × ℕ) × ℕ) × ℕ)
  refine pay_swing y.fst.fst.fst.fst (y.fst.fst.snd.snd.get y.fst.snd)
    (Flip.fixed_cell z.fst.fst.fst.fst.snd z.snd z.fst.snd)
    (fun s : Tick (fun q : Tick u => v q.1) => ((a s.1.1,s.1.2.val),s.2.val))
    (fun i => c i.1.1) ?_
  intro i
  exact (Nat.cast_le.mpr ((g i.1.1).panel.count _ (p _ _ i.1.2.isLt))).trans
    (le_add_of_nonneg_right zero_le_one)


end NR15.Shuttle
