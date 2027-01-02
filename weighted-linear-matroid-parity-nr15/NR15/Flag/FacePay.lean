import NR15.Flag.Face

/-! End-to-end exposed pivot: visible sheet, cut sheet, signed
charges, partner labels, and the refreshed postorder. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Face
open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Front
open Wedge Spin Spin.Deferred Ledger.Pack
open NR53.Phys.Reader.Collect.Balance
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {X : I → Wave F} {M : I → Mem (Pile F)} {H S N D : I → ℕ} {δ : ℝ}

local notation "A" => (fun i => cost δ (H i) (S i) (N i) (D i))
local notation "R" => (fun i => Wave.inHand (X i) (M i))
variable (d : 0 < δ) (z : ∀ i, Space (X i) (M i) (H i) (S i) (N i) (D i))
include d z

theorem paid_rebuild :
    Paid F R (fun i => Unpack.rebuild (X i).job (M i)) A := by
  have b : Budget A := fun i => (z i).budget d
  have p := Paid.input (F:=F) (a:=R) (T:=A)
  let l := fun i => (X i).bareWave
  have m : ∀ i, Wave.Capacity (l i) := fun i =>
    ⟨(z i).capacity.old,(z i).capacity.room,(z i).capacity.same,(z i).capacity.rows⟩
  have w := fun i => (z i).axes d
  have v := fun i => (z i).chart d
  have x := p.fst.seq (Wave.paid_job l b w m
    v)
  have g := x.fst.fst.pair x.fst.snd.fst
  let u := fun i => (Unpack.layout (X i).job.1,M i)
  have w : Budget (fun i => (logFactor (D i):ℝ)) :=
    fun i => Nat.one_le_cast.mpr (logFactor_pos _)
  have c := (g.pair p.snd).seq
    ((Unpack.paid_columns u w (fun i => (z i).pile)).mono (fun i => (z i).unpack d))
  exact (g.fst.pair (g.snd.pair c)).pair x.snd

theorem paid_refreshed :
    Paid F R (fun i => (X i).job.refreshed) A := by
  let a i := Unpack.rebuild (X i).job (M i)
  have c := (Post.paid_refresh d a H S (fun i => (z i).capacity.old)
    (fun i => (z i).window)).mono (U:=A) (fun i => (z i).refresh d)
  exact ((paid_rebuild d z).seq c).congr (fun i =>
    Unpack.refreshed (z i).columns (z i).uses)

theorem paid_pivot : Paid F R (fun i => (X i).answer) A := by
  have b : Budget A := fun i => (z i).budget d
  have p := Panel.paid_flip d (fun i => (X i).flipArg) H S
    (fun i => (z i).slots.pos) (fun i => (z i).pos)
    (fun i => (z i).capacity.room) (fun i => (z i).high) (fun i => (z i).quota)
  have l (i) : Panel.fee δ (H i) (S i) (X i).width ≤ A i := by
    apply le_trans _ ((z i).basic d)
    unfold Panel.fee
    gcongr
    exact (z i).width
  exact Wave.paid_sheet X b (fun i => (z i).axes d) (fun i => (z i).capacity)
    (fun i => (z i).chart d) Paid.input.fst (p.mono l) (paid_refreshed d z)

end NR15.Flag.Face

