import NR15.Root.MdPreparation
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
variable {ρ : ℕ} {v : Raw} {lit p : Mem Bool} {s : Pack.Strip} {C : Call F}


open Replace.Partial NR53.Front Phys.Reader.Collect.Balance
variable {κ : Replace.Packet F} {g : Grid F} {x : Pack.Board} {r₀ : Mem (Pile F)}
local notation "pt" => Postorder.Split.cut


open Postorder.Split.Pages.Compressed
variable {b₂ : Folio F} {M₁ N₁ : Mem (Pile F)} {B₀ : ℝ} {s₀ : ℝ}
variable {X : ι → Folio F} {P₁ P₂ : ι → Mem (Pile F)} {L : ι → ℝ}


def archivePrice (δ : ℝ) (N H M : ℕ) :=
  area (8192*(H*H)) (128*N) * (logFactor (128*N) : ℝ) +
    if 2*(M*M) ≤ H then 0 else WideChoice.tariff (9/4+δ) (8192*(H*H)) (128*N)

theorem price_scaled (δ : ℝ) (M : ℕ) (a : k ≤ 8192*(H*H)) (c : q ≤ 128*N)
    (r : t ≤ 128*N) :
    area k q * (logFactor t:ℝ) ≤ archivePrice δ N H M := by
  refine le_trans ?_ (le_add_of_nonneg_right ?_)
  · unfold area;gcongr;exact logFactor_mono r
  split
  · exact le_rfl
  exact WideChoice.nonneg ..

theorem little (δ : ℝ) (M : ℕ) (a : k ≤ 8192*(H*H)) (c : q ≤ 128*N) :
    area k q ≤ archivePrice δ N H M :=
  (le_mul_of_one_le_right (by unfold area;positivity) (show (1:ℝ) ≤ logFactor q by
    exact_mod_cast logFactor_pos _)).trans (price_scaled δ M a c c)

theorem tiny (δ : ℝ) (M H : ℕ) (c : q ≤ 128*N) :
    (q:ℝ) ≤ archivePrice δ N H M := (area_le _ _ (little δ M (Nat.zero_le _) c (H:=H))).2.1

theorem entry_cost (h : (2:ℝ) ≤ 9/4+δ) (p : 0 < x.span)
    (a : x.1.table.1 ≤ 64*(H*H)) (c : x.1.count ≤ 64*N) (w : x.1.watch.1 ≤ 16*(H*H))
    (r : x.span ≤ N) (y : H*H ≤ N) :
    Tariff (9/4+δ) x M H (archivePrice δ N H M) := by
  refine ⟨?_,?_,p,?_,?_⟩
  · simpa only [Pack.fee,area,mul_comm] using
      (little δ M (H:=H) (N:=N) (k:=x.1.watch.1) (q:=x.1.count) (by omega) (by omega))
  · rw [Pack.Board.gridTime,Pack.Board.rowTime,← mul_assoc]
    exact price_scaled δ M (by omega) (by omega) (by change x.1.count ≤ _;omega)
  · intro e
    rw [archivePrice,ite_eq_right e]
    refine le_trans ?_ (le_add_of_nonneg_left (by unfold area;positivity))
    exact WideChoice.increase h (by omega) (by omega)
  apply le_trans _ (little δ M (k:=8192*(H*H)) (q:=128*N) le_rfl le_rfl)
  change ((x.1.table.1:ℝ)+1)*((x.span:ℝ)+x.1.table.1+1)+
    (x.span:ℝ)*((64*H:ℕ):ℝ)^2 ≤ area _ _
  have f : x.span + x.1.table.1 ≤ 128*N := by omega
  have g : ((64*H:ℕ):ℝ)^2 = ((4096*(H*H):ℕ):ℝ) := by push_cast;ring
  rw [g]
  have u : (x.span:ℝ)+x.1.table.1 ≤ ((128*N:ℕ):ℝ) := by exact_mod_cast f
  have l : (x.1.table.1 : ℝ) + ((4096*(H*H):ℕ):ℝ) ≤ ((8192*(H*H):ℕ):ℝ) :=
    by exact_mod_cast (show x.1.table.1 + 4096*(H*H) ≤ 8192*(H*H) by omega)
  have v : (x.span:ℝ) ≤ ((128*N:ℕ):ℝ) := by exact_mod_cast (show x.span ≤ 128*N by omega)
  calc
    _ ≤ ((x.1.table.1:ℝ)+1)*(((128*N:ℕ):ℝ)+1)+
        (((128*N:ℕ):ℝ)+1)*((4096*(H*H):ℕ):ℝ) := by
          gcongr;exact v.trans (le_add_of_nonneg_right zero_le_one)
    _ = ((x.1.table.1:ℝ) + ((4096*(H*H):ℕ):ℝ) + 1)*(((128*N:ℕ):ℝ)+1) := by ring
    _ ≤ _ := by unfold area;gcongr

theorem edge_cost {b : Mem Bool} {z : Postorder.Job F}
    (f : #(Bands.rowSet z.width b) ≤ H*H) (w : z.width ≤ N) (c : z.count ≤ N) (p : 0 < H*H) :
    indexFee (b,z) ≤ archivePrice δ N H M := by
  have r := little δ M (H:=H) (N:=N) (k:=2*(H*H)+2) (q:=N) (by omega) (by omega)
  refine le_trans ?_ r
  change ((z.width:ℝ)+1)+z.count*(↑(#(Bands.rowSet z.width b))+1:ℝ) ≤ area _ _
  have e : (z.width:ℝ) ≤ N := by exact_mod_cast w
  have t : (z.count:ℝ) ≤ N := by exact_mod_cast c
  have u : (#(Bands.rowSet z.width b):ℝ) ≤ ((H*H:ℕ):ℝ) := by exact_mod_cast f
  apply le_trans (show _ ≤ ((N:ℝ)+1)+N*(((H*H:ℕ):ℝ)+1) from
    add_le_add (add_le_add e le_rfl) (mul_le_mul t (add_le_add u le_rfl) (by positivity) (by positivity)))
  unfold area
  push_cast
  nlinarith [show 0 ≤ (N:ℝ)*H*H by positivity]

end NR15.Root.Rank
