import NR15.Root.MdBrush
import NR15.Press.Plan
import NR53.WideLabSurveySize

set_option autoImplicit false
noncomputable section
namespace NR53.Branched.UpperFile.Wave
open NR53.Branched.Refill
variable {F : Type} [Field F] [DecidableEq F]
/-! Extract the two boards with a variable source of postorder updates. -/
section
variable {J : Type*} {T : J → ℝ} (a : J → Wave F) (b₀ : Budget T)
  (w₀ : ∀ i, ((a i).width:ℝ) ≤ T i)
  (d : ∀ i, Capacity (a i)) (m : ∀ i, ((a i).height:ℝ)*(a i).width ≤ T i)
variable {Y : Type} {z : J → Y}
  (view : Paid F z (fun i => (a i).bareWave) T)

include b₀ w₀ d m view

def reassemble (x : Wave F) (κ : Replace.Packet F) : Output F :=
  ((x.answer.1.1,κ),x.answer.2)

theorem combine (r : J → Replace.Packet F)
    (fl : Paid F z (fun i => Flip.run (a i).flipArg) T)
    (jo : Paid F z r T) :
    Paid F z (fun i => reassemble (a i) (r i)) T := by
  let u := fun i => (a i).bareWave
  have v := Fixed.var (F:=F) (X:=Wave F)
  have p := v.fst.fst.fst.fst.pair (v.snd.fst.fst.pair
    (v.snd.fst.snd.pair v.snd.snd.fst))
  let y := fun i => (a i).current
  have e : Paid F z y T := (view.seq (p.paid u b₀)).pair fl
  have k (i) : ((visible (y i)).1:ℝ) ≤ (a i).height := Nat.cast_le.mpr (d i).rows
  have g (i) : ((y i).2.1:ℝ) = (a i).width := congrArg Nat.cast (d i).same
  have z (h) := e.seq (paid_prune h y b₀ (fun i => (g i).trans_le (w₀ i))
    (fun i => (k i).trans ((Nat.cast_le.mpr (d i).room).trans (w₀ i)))
    (fun i => by rw [g];exact (mul_le_mul_of_nonneg_right (k i)
      (Nat.cast_nonneg _)).trans (m i)))
  exact (((z false).pair (view.seq (paid_raised u b₀ w₀))).pair
    jo).pair ((view.seq (paid_nextLabels u b₀ w₀)).pair (z true))

end


end NR53.Branched.UpperFile.Wave
end

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Mid
open NR53 NR53.Branched.UpperFile
open NR53.Front (Pile)
open NR53.Wedge Spin Spin.Deferred Wedge.Recover

open NR53.Phys NR53.Phys.Reader.Collect.Balance NR53.Branched.Rescan.Period
open NR15.Flag Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {δ : ℝ}
  {n h s t m j d D i l k : ℕ} {T : ι → ℝ}
  {x : Wave F} {M : Mem (Pile F)} {Z : List (Fin x.width)}
  {sides₀ : Fin x.width → Bool} {root ρ : Fin x.width → Fin x.width}
  {c : Upper (Fin x.width)} {π τ : Fin x.width → ℤ}
  {Q : FamilyOut F (Fin x.width)} {Δ : Set (Fin x.width)} {W : List (Fin x.width)}
  {A : Form F (Fin x.width → F)}
  {A₀ : Ext F (Fin x.width → F) ≃ₗ[F] Ext F (Fin x.width → F)}
  {u y : Ext F (Fin x.width → F)} {w b : ℤ}
variable {N H S L P : ι → ℕ} {X : ι → Wave F} {B : ι → Mem (Pile F)} {G : ι → NR53.Job F}

open NR53.Postorder.Split NR53.Postorder.Split.Pages
open NR53.Postorder.Split.Pages.Compressed
open NR53.Branched NR15.Flag.Panel

variable {Y : ∀ i, List (Fin (X i).width)}
open NR15.Root.Pivot
theorem brush_cost (e : 0 < δ) (V : ι → Grid F)
    (a : ∀ i, Conditions (X i) (B i) (P i) (Y i) (N i) (H i) (S i) (L i)) :
    Paid F (fun i => (((brush (X i) (V i)).inHand (B i),thin (X i).operand),H i,N i))
      (fun i => (boards (X i) (V i),(X i).notes,(X i).mapAt))
      (fun i => Press.bill δ (H i) (S i) (N i)) := by
  let T := fun i => Press.bill δ (H i) (S i) (N i)
  have g := fun i => (a i).eligible
  have d := fun i => (g i).sized
  have width (i) : (X i).width ≤ N i := by
    have c := (a i).given.size
    change (X i).width + _ + 1 ≤ N i at c
    omega
  have o (i) : Press.Room δ (H i) (S i) (N i) :=
    ⟨(a i).lists.pos,(a i).lists.outer,(a i).width.trans_le (width i),e⟩
  have b₀ : Budget T := fun i => (o i).one
  have w₀ (i) : ((X i).width:ℝ) ≤ T i := (Nat.cast_le.mpr (width i)).trans (o i).line
  have m (i) : ((X i).height:ℝ)*(X i).width ≤ T i := by
    refine le_trans ?_ (o i).floor
    have hl := (a i).height.trans (Nat.mul_le_mul_left _ (o i).le)
    exact_mod_cast Nat.mul_le_mul hl (width i)
  let v := fun i => (brush (X i) (V i)).bareWave
  let z := fun i => (X i).operand
  have room : ∀ i, Wave.Capacity (brush (X i) (V i)) := fun i =>
    @brush_capacity _ _ _ _ ⟨(a i).width.ne'⟩ _ (d i)
  let u := fun i => (((brush (X i) (V i)).inHand (B i),thin (X i).operand),H i,N i)
  have f := Paid.input (a:=u) (F:=F) (T:=T)
  have view := f.fst.fst.fst
  have r : Paid F u (fun i => (thin (z i),B i)) T :=
    f.fst.snd.pair f.fst.fst.snd
  have q := r.seq (Canvas.fast_paid e S z Y (fun i => (g i).valid) B L
    (fun i => (g i).uses) (fun i => (g i).bounded) (fun i => (a i).given)
      (fun i => (a i).lists))
  have l := Flat.paid (N:=N) e (fun i => (brush (X i) (V i)).flipArg) (fun i => (a i).load)
    (fun i => (a i).height) (fun i => (a i).given.cap) width
    (fun i => (d i).room) (fun i => (a i).width)
  have fl := ((view.seq (Wave.paid_flipArg v b₀ w₀)).pair f.snd).seq
    (l.mono (fun i => (o i).panel le_rfl))
  exact (Wave.combine (fun i => brush (X i) (V i)) b₀ w₀ room m view _ fl q.fst).pair q.snd

end NR15.Root.Mid
