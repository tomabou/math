import NR15.Root.MdPrior
import NR53.WideLabParcelProbes
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Rank
open NR53 NR53.Nested NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred.Ledger
open NR53.Wedge.Spin.Deferred.Ledger.Masks
open NR53.Phys NR53.Repair NR53.Repair.Actual NR53.Postorder
open Matrix Finset NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b a M t u k q r : ℕ} {A : Assay F} {c : Duo F}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ} {D : ℕ}
  {N₀ H₀ M₀ D₀ d₀ : ι → ℕ} {e : Fin n ↪ Fin d}


open Branched Branched.Reduce Palette Pack Split Split.Pages Split.Pages.LocalPath
open Contacts.Remap.Runs
variable {ρ : ℕ}  {lit p : Mem Bool} {s : Pack.Strip} {C : Call F}


open Replace.Partial NR53.Front Phys.Reader.Collect.Balance
variable {κ : Replace.Packet F} {g : Grid F} {x : Pack.Board} {r₀ : Mem (Pile F)}
local notation "pt" => Postorder.Split.cut


open Postorder.Split.Pages.Compressed
variable {b₂ : Folio F} {M₁ N₁ : Mem (Pile F)} {B₀ : ℝ} {s₀ : ℝ}
variable {X : ι → Folio F} {P₁ P₂ : ι → Mem (Pile F)} {L : ι → ℝ}


structure Dues (b₂ : Folio F) (s₀ : ℝ) (M H : ℕ) (B₀ α : ℝ) : Prop where
  money : 1 ≤ B₀
  toll : 1 ≤ α
  dim : (b₂.dim:ℝ) ≤ B₀
  list : (b₂.cut.1:ℝ) ≤ B₀
  live : (b₂.active.1:ℝ) ≤ B₀
  plan : Agenda.cost b₂.orders ≤ B₀
  top : indexFee (b₂.lit,archiveJob b₂.upper) ≤ B₀
  low : indexFee (b₂.cold,archiveJob b₂.tape) ≤ B₀
  notice : Notice.Fits b₂.notice B₀
  above : Tariff s₀ (b₂.high,b₂.dim) M H B₀
  below : Tariff s₀ (b₂.low,b₂.width) M H B₀
  a : area b₂.high.table.1 b₂.dim * α ≤ B₀
  b : area b₂.low.table.1 b₂.width * α ≤ B₀
  gather : area b₂.raw.plan.1 b₂.dim ≤ B₀

structure Depths (b₂ : Folio F) (M₁ N₁ : Mem (Pile F)) (M H : ℕ) (α : ℝ) : Prop where
  above : Shortened (b₂.high,b₂.dim) M H M₁
  below : Shortened (b₂.low,b₂.width) M H N₁
  up : ∀ j < b₂.dim, (logFactor (M₁ j).2.1:ℝ) ≤ α
  down : ∀ j < b₂.width, (logFactor (N₁ j).2.1:ℝ) ≤ α

def brief (b : Folio F) :=
  (b.notice,b.notice.script,b.notice.choices)

variable (X) (v : ∀ i, Dues (X i) s₀ (M₀ i) (H₀ i) (S i) (L i))
include v

theorem listed : Paid F X (fun i => (X i).active) S := by
  have a : Paid F X X S := Paid.input
  have y := Fixed.var (F:=F) (X:=(ℕ × Mem Bool) × ℕ)
  exact (a.fst.fst.fst.snd.fst.fst.pair a.snd.snd.snd.fst.fst).seq
    (Fixed.left.enumerate (y.fst.snd.get y.snd) _ (fun i => (v i).money) (fun i => (v i).dim))

theorem paths : Paid F X (fun i => (X i).orders) S := by
  have a : Paid F X X S := Paid.input
  let top := a.fst.fst.fst
  let low := a.fst.fst.snd
  have k := a.fst.snd
  have l := k.fst.fst
  exact ((top.fst.pair top.snd.fst.snd).pair (low.fst.pair low.snd.fst.snd)).pair
    (l.snd.snd.fst.pair (k.snd.snd.snd.snd.snd.fst.pair l.fst.snd.snd))

theorem directed : Paid F X (fun i => (X i).orders.plan) S :=
  (paths X v).seq ((Agenda.paid_plan _).mono (fun i => (v i).plan))

theorem above : Paid F X (fun i => (X i).high) S := by
  have a : Paid F X X S := Paid.input
  have h : Budget S := fun i => (v i).money
  have d : Fixed F (fun b : Folio F => (b.current,b.cut)) := by circuit
  have z := (d.paid X h).seq (RestoreRun.paid_image _ h (fun i => (v i).list))
  have k : Fixed F (fun x : Folio F => archiveJob x.upper) := by unfold archiveJob;circuit
  have p : Paid F X (fun _ => ((0,fun _ => 0):Ids)) S :=
    ((Fixed.num 0).pair (Fixed.num 0).empty).paid X h
  exact ((k.paid X h).pair (a.snd.fst.fst.pair (p.pair z))).seq (paid_striped _ h
    (fun i => by change ((0:ℕ):ℝ) ≤ _; rw [Nat.cast_zero]; exact zero_le_one.trans (v i).money) (fun i => (v i).top))

theorem below : Paid F X (fun i => (X i).low) S := by
  have a : Paid F X X S := Paid.input
  have h : Budget S := fun i => (v i).money
  have d : Fixed F (fun b : Folio F => b.old) := by circuit
  have z := ((d.paid X h).pair (listed X v)).seq (RestoreRun.paid_image _ h (fun i => (v i).live))
  have k : Fixed F (fun x : Folio F => archiveJob x.tape) := by unfold archiveJob;circuit
  have p := (directed X v).seq (Agenda.paid_ends _ h (fun i => (v i).list))
  exact ((k.paid X h).pair (a.snd.fst.snd.pair (p.pair z))).seq (paid_striped _ h
    (fun i => (v i).list) (fun i => (v i).low))

theorem addressed : Paid F X (fun i => (X i).notice) S := by
  have a : Paid F X X S := Paid.input
  have h : Budget S := fun i => (v i).money
  have d : Fixed F (fun b : Folio F => b.old) := by circuit
  have r : Paid F X (fun i => (X i).raw) S :=
    (((paths X v).seq ((Agenda.paid_layout _).mono (fun i => (v i).plan))).pair
      a.fst.fst.fst.snd.fst.fst).pair (((above X v).pair (below X v)).pair (d.paid X h))
  have y := a.snd.snd
  exact ((r.pair a.fst.snd).pair ((directed X v).pair y.snd.snd)).pair
    ((y.fst.snd.pair (listed X v)).pair (y.snd.fst.snd.pair (y.fst.fst.pair y.snd.fst.fst)))

theorem paid_brief : Paid F X (fun i => brief (X i)) S := by
  have p := addressed X v
  exact p.pair (p.seq (Notice.paid _ (fun i => (v i).money) (fun i => (v i).notice)))

abbrev Stage (F : Type) := (Folio F × Mem (Pile F) × Mem (Pile F)) × ℕ × ℕ
variable (P₁ P₂)
local notation "Y" => (fun i => ((X i,P₁ i,P₂ i),M₀ i,H₀ i))
variable (P : ProductSpec F s₀ (fun n b => b ≤ n)) (hs : 2 < s₀)
  (m : ∀ i, Depths (X i) (P₁ i) (P₂ i) (M₀ i) (H₀ i) (L i))

include P hs m

theorem stubsA : Paid F Y (fun i => readStubs ((X i).above (P₁ i))) S := by
  have a : Paid F Y Y S := Paid.input
  have x := a.fst.fst
  have y := (((x.seq (above X v)).pair x.fst.fst.fst.snd.fst.fst).pair a.fst.snd.fst).pair a.snd
  exact (y.seq (paid_adapt P hs _ (fun i => (v i).above) (fun i => (m i).above)
    (fun i => (v i).toll) (fun i => (m i).up) (fun i => (v i).a))).seq (pay_readStubs _
      (fun i => (v i).money) (fun i => (le_add_of_nonneg_right zero_le_one).trans
        ((Pack.unit_fee _).trans (v i).above.size)))

theorem stubsB : Paid F Y (fun i => readStubs ((X i).below (P₂ i))) S := by
  have a : Paid F Y Y S := Paid.input
  have x := a.fst.fst
  have y := (((x.seq (below X v)).pair x.fst.fst.snd.snd.fst.fst).pair a.fst.snd.snd).pair a.snd
  exact (y.seq (paid_adapt P hs _ (fun i => (v i).below) (fun i => (m i).below)
    (fun i => (v i).toll) (fun i => (m i).down) (fun i => (v i).b))).seq (pay_readStubs _
      (fun i => (v i).money) (fun i => (le_add_of_nonneg_right zero_le_one).trans
        ((Pack.unit_fee _).trans (v i).below.size)))

theorem paid_probes : Paid F Y (fun i => (X i).probes (P₁ i) (P₂ i)) S := by
  have a : Paid F Y Y S := Paid.input
  have x := a.fst.fst.seq (paid_brief X v)
  have r := x.fst.pair x.snd.fst.fst.snd.fst
  have p := (stubsA X P₁ P₂ v P hs m).pair (stubsB X P₁ P₂ v P hs m)
  exact (r.pair p).seq (paid_gathered _ (fun i => (v i).money)
    (fun i => area_le _ _ (v i).gather))

end NR15.Root.Rank
