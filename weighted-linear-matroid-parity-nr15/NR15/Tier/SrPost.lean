import NR15.Tier.SrCursor

/-! Gather, copy and publish price updates without charging for a
local solver on dormant components. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Forest.Review
open Finset Matrix Module Skew Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Branched Branched.Refill Postorder Postorder.Split Contacts.Remap Observed
variable {F : Type} [Field F] [DecidableEq F] {n m c l k o d i j a b : ℕ}
  {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}
  {y : Refill.File F} {vr : Fast.Ranges} {labels : Mem ℕ} {fees : Mem ℤ}
  {e : Fin m ↪ Fin n} {κ : Replace.Packet F}
variable {α β γ ω : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ}
  {Y : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r₀ : Bool} {x z : Fin n} {heads : Mem ℕ} {lit : Mem Bool}

variable {v : Addresses} {w : Mem Bool} {g : Flip.Board F} {side : Fin n → Bool}
  {J : Matrix (Fin n) (Fin n) F}
variable {r p h : ℕ} {S : Selection r} {V U : Selection p} {book : Layout p S n}
  {τ : Reprice.Task (↥V) m} {w' : Fin p → ℤ} {L : Prices r h} {init : Fin n → ℤ}
  {mates : Mem ℕ}
open Gauge Wedge.Spin.Crop Phys.Uncut Phys.Uncut.Timeline.Track
variable {issuer : Issuer F} {δ : ℝ} {solver : Sparse.Input F → Sparse.Stage F}
  {result : Sparse.Stage F}
variable {D : Data F}

variable {a₀ : ι → Cursor F} {u : Cursor F} {fees : Data F → ℕ → ℝ}
  {domain : Data F → Prop}

namespace Cursor
theorem base_shrink (h : ∀ i, Ready (a₀ i).1) :
    Paid F a₀ (fun i => (a₀ i).packet) (fun i => (a₀ i).base) := by
  have p := Paid.input (F:=F) (a:=a₀) (T:=fun i => (a₀ i).base)
  have v := base_ids (F:=F) a₀
  exact (p.fst.fst.fst.pair (p.snd.pair (base_span h))).pair (v.fst.fst.pair v.snd)
theorem base_copy (h : ∀ i, Ready (a₀ i).1) :
    Paid F a₀ (fun i => Relay.copy (a₀ i).file (a₀ i).1.runs (a₀ i).2 (a₀ i).span
      (a₀ i).width) (fun i => (a₀ i).base) := by
  let T := fun i => (a₀ i).base
  have b : Budget T := fun i => (a₀ i).base_pos
  have p := Paid.input (F:=F) (a:=a₀) (T:=T)
  have n := fixed_width (Fixed.var (F:=F) (X:=Cursor F)).fst
  have v := n.payTab (.num 0) Fixed.right a₀ b (fun i => (a₀ i).width_base)
  exact (p.fst.fst.fst.pair (p.snd.pair (base_span h))).pair
    ((n.paid a₀ b).pair (v.pair v))

theorem base_skip (h : ∀ i, (a₀ i).Active) :
    Paced F a₀ (fun i => (a₀ i).skip) (fun i => (a₀ i).base) (fun i => (a₀ i).depth) := by
  let Q := fun i => (a₀ i).depth
  have v := (base_copy (fun i => (h i).1)).paced Q
  exact (v.seq ((Splice.paced_run _ (Q:=Q) (fun _ => logFactor_pos _)).mono
    (fun i => Data.slot_copy (h i).1 (h i).2))).pair (((base_empty a₀).snd).paced Q)

theorem base_gather (h : ∀ i, (a₀ i).Active) :
    Paced F a₀ (fun i => (a₀ i).input) (fun i => (a₀ i).base) (fun i => (a₀ i).depth) := by
  let T := fun i => (a₀ i).base
  let Q := fun i => (a₀ i).depth
  have v := (base_shrink (fun i => (h i).1)).paced Q
  have c := v.seq ((Relay.paced _ (Q:=Q) (fun _ => logFactor_pos _)).mono
    (fun i => Data.slot_shrink (h i).1 (h i).2))
  have x := Paced.input (F:=F) (a:=a₀) (T:=T) (Q:=Q)
  have u := (x.fst.pair ((base_ids a₀).paced Q)).pair c
  exact u.thenPaid (paid_gather _ (fun i => (a₀ i).base_pos)
    (fun i => ⟨(a₀ i).height_base ,(a₀ i).cols_base ,Data.slot_display (Data.live.mp (h i).2).2⟩))



theorem base_emit (issuer : Issuer F) (g : HotSolves solver)
    (h : ∀ i, (a₀ i).Active)
    (s : ∀ i, (a₀ i).base ≤ T i)
    (r : Paced F a₀ (fun i => (a₀ i).stage solver) T (fun i => (a₀ i).depth)) :
    Paced F a₀ (fun i => emit (a₀ i).width (a₀ i).mark (a₀ i).ids ((a₀ i).stage solver))
      T (fun i => (a₀ i).depth) := by
  let Q := fun i => (a₀ i).depth
  have b : Budget T := fun i => (a₀ i).base_pos.trans (s i)
  have x := (fixed_width (Fixed.var (F:=F) (X:=Cursor F)).fst).paid a₀ b
  have y := ((x.pair ((base_ids a₀).mono s)).paced Q).pair r
  have p := y.thenFixed fixed_grow b
  have z := p.seq ((Splice.paced_run _ (Q:=Q) (fun _ => logFactor_pos _)).mono
    (fun i => (Data.slot_grow (h i).1 (h i).2 ((h i).1.hot_trace (h i).2 issuer g).2).trans (s i)))
  exact z.pair ((((base_mark a₀).mono s).paced Q).pair
    (y.thenPaid (paid_report _ b (fun i => (a₀ i).width_base.trans (s i)))))

end Cursor

end NR53.Repair.Actual.Forest.Review
