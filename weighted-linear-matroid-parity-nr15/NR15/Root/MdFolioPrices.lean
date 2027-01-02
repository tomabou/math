import NR15.Root.MdFolioLedger
import NR15.Root.MdFolioReading
import NR53.WideLabShortCollect
import NR53.WideLabPostGuide
import NR15.Root.MdFolioRaw
import NR15.Root.MdFileDues
import NR15.Roll.Done
import NR15.Root.MdTrial

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

noncomputable section
namespace NR15.Root.Cargo.Reopen
open NR53 NR53.Nested NR53.Branched NR53.Branched.UpperFile
open NR53.Phys NR53.Phys.Reader NR53.Repair NR53.Repair.Actual
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Wedge.Spin.Deferred.Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open NR53.Postorder.Split
open NR53.Front (Pile)
open Finset Matrix Module Skew NR15.Root.Mid NR15.Root.Weave NR15.Root.Pivot
open NR15.Root.Rank NR15.Root.Slice NR15.Root.Needles
open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR53.Phys.Reader.Collect.Balance NR53.Repair.Actual.Forest
open NR53.Postorder.Split.Pages.Compressed NR15.Run
open NR53.Repair.Actual.Middle.Veil.Prefixes
open scoped Classical

variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ} {δ : ℝ}
    {t : ℝ} {x : Reopen F}

open NR53.Replace NR53.Replace.Partial NR53.Replace.Adaptive
open NR53.Branched.Reduce NR53.Wedge.Spin.Deferred.Ledger.Pack
open NR53.Postorder.Split.Pages
open NR53.Contacts.Remap.Runs
variable {h k i : ℕ} {s : Script} {v : Call F}



variable {j q len : ℕ} {j₀ q₀ len₀ : ι → ℕ}


variable {N H M : ℕ}

structure Generous (s : Script) (N H : ℕ) : Prop where
  depth : s.cuts.1 ≤ 64*(H*H)
  count : s.count ≤ 64*N
  wide : s.width ≤ N
  room : H*H ≤ N
  high : 1 ≤ H*H

namespace Generous
variable (g : Generous s N H) (δ : ℝ) (M : ℕ)
include g

theorem standard :
    ((s.cuts.1:ℝ)+1)*((s.width:ℝ)+s.cuts.1+1) + (s.width:ℝ)*((64*H:ℕ):ℝ)^2 ≤
      Rank.archivePrice δ N H M := by
  obtain ⟨a,_,r,y,_⟩ := g
  apply le_trans _ (little δ M (k:=8192*(H*H)) (q:=128*N) le_rfl le_rfl)
  change ((s.cuts.1:ℝ)+1)*((s.width:ℝ)+s.cuts.1+1)+
    (s.width:ℝ)*((64*H:ℕ):ℝ)^2 ≤ area _ _
  have f : s.width + s.cuts.1 ≤ 128*N := by omega
  have g : ((64*H:ℕ):ℝ)^2 = ((4096*(H*H):ℕ):ℝ) := by push_cast;ring
  rw [g]
  have u : (s.width:ℝ)+s.cuts.1 ≤ ((128*N:ℕ):ℝ) := by exact_mod_cast f
  have l : (s.cuts.1 : ℝ) + ((4096*(H*H):ℕ):ℝ) ≤ ((8192*(H*H):ℕ):ℝ) :=
    by exact_mod_cast (show s.cuts.1 + 4096*(H*H) ≤ 8192*(H*H) by omega)
  have v : (s.width:ℝ) ≤ ((128*N:ℕ):ℝ) := by exact_mod_cast (show s.width ≤ 128*N by omega)
  calc
    _ ≤ ((s.cuts.1:ℝ)+1)*(((128*N:ℕ):ℝ)+1)+
        (((128*N:ℕ):ℝ)+1)*((4096*(H*H):ℕ):ℝ) := by
          gcongr;exact v.trans (le_add_of_nonneg_right zero_le_one)
    _ = ((s.cuts.1:ℝ) + ((4096*(H*H):ℕ):ℝ) + 1)*(((128*N:ℕ):ℝ)+1) := by ring
    _ ≤ _ := by unfold area;gcongr


theorem substantial :
    s.1.rankBill ≤ Rank.archivePrice δ N H M := by
  obtain ⟨a,c,r,y,p⟩ := g
  apply le_trans _ (little δ M (k:=2*s.cuts.1+1) (q:=66*N) (by omega) (by omega))
  change ((s.cuts.1:ℝ)+1)*((s.width:ℝ)+2*s.count+2) ≤ area _ _
  have h : s.width + 2*s.count ≤ 2 * (66*N) := by omega
  have f : (s.width:ℝ) + 2*s.count + 2 ≤ 2 * (((66*N:ℕ):ℝ)+1) := by
    exact_mod_cast (show s.width + 2*s.count+2 ≤ 2*(66*N+1) by omega)
  exact (mul_le_mul_of_nonneg_left f (show 0 ≤ (s.cuts.1:ℝ)+1 by positivity)).trans
    (by unfold area;push_cast;apply le_of_eq;ring)

theorem visits :
    s.usage ≤ Rank.archivePrice δ N H M := by
  obtain ⟨a,c,r,y,p⟩ := g
  apply le_trans _ (price_scaled δ M (k:=s.cuts.1) (q:=64*N)
    (t:=s.count) (by omega) (by omega) (by omega))
  have k : ((s.count:ℝ)+1) ≤ (((64*N:ℕ):ℝ)+1) :=
    add_le_add (Nat.cast_le.mpr c) le_rfl
  have w : (s.width:ℝ) ≤ ((64*N:ℕ):ℝ) := Nat.cast_le.mpr (by omega)
  have z : (1:ℝ) ≤ logFactor s.count := by exact_mod_cast logFactor_pos _
  have m := k.trans (le_mul_of_one_le_right (by positivity) z)
  have b := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α:=ℝ) s.cuts.1))
    (Nat.cast_nonneg (α:=ℝ) (logFactor s.count))
  apply (add_le_add m b).trans
  unfold area
  nlinarith [show 0 ≤ (s.cuts.1:ℝ)*logFactor s.count by positivity]

theorem large (d : 0 < δ) (z : ¬ 2*((8*M)*(8*M)) ≤ 64*H) :
    WideChoice.tariff (9/4+δ) s.cuts.1 (s.cuts.1+s.width) ≤
      Rank.archivePrice δ N H M := by
  obtain ⟨a,c,r,y,p⟩ := g
  have v : ¬2*(M*M) ≤ H := by
    rw [show 8*M*(8*M)=64*(M*M) by ring] at z
    omega
  rw [archivePrice,ite_eq_right v]
  refine le_trans ?_ (le_add_of_nonneg_left (by unfold area;positivity))
  exact WideChoice.increase (by linarith) (by omega) (by omega)
end Generous

theorem Readings.recover (d : 0 < δ) (u : Readings x j q len δ t)
    (e : x.plan.width = x.wide) (h : Pack.Checked x.wide (x.plan.unpack x.answer)) :
    Recovering x j q len δ t := by
  obtain ⟨w,p⟩ := u.indexed
  have c := p.stored.2.2
  have k := c.pos
  have b : Generous x.plan x.total x.high :=
    ⟨c.depth,c.count,c.span,c.cap,Nat.mul_pos k k⟩
  refine ⟨u,e.symm ▸ NeZero.pos x.wide,e,p.route.sorted.checked,h,
    (b.substantial δ x.side).trans u.dues,(b.visits δ x.side).trans u.dues,
    fun z => (b.large δ x.side d z).trans u.dues,?_⟩
  change ((x.plan.cuts.1:ℝ)+1)*((x.wide:ℝ)+x.plan.cuts.1+1)+
    (x.wide:ℝ)*((64*x.high:ℕ):ℝ)^2 ≤ t
  rw [← e]
  exact (b.standard δ x.side).trans u.dues

end NR15.Root.Cargo.Reopen
