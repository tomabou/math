import Rank2.OnlineBatch.Bundle
import Rank2.OnlineBatch.Hardware
import Rank2.Large.Catalog

/-! A common online allowance for both trials, the color scan and
the determinant conditions. Only the depth of the persistent dictionaries
is needed beyond the cost of the numerical kernels. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
set_option maxRecDepth 8192
namespace Rank2.Online.Batch
open Large Listing Polynomial

def bands (r : ℕ) := Assemble.colours (r^8)

def allowance (m r k : ℕ) := k + 512 * (limit m + limit (r^739)
  + limit (bands r*2) + limit (bands r*(4*width m)) + limit (m*2)) + 32768

structure Gear (d m r : ℕ) where
  {G : ℕ}
  {R : ℕ[X]}
  {Z : ℕ[X]}
  machine : Trial.Hardware d m r G R Z

variable {d m r G k c : ℕ} {R Z : ℕ[X]} {u : Trial.Hardware d m r G R Z}
    {I J C : Type} [Fintype I] [Address I] [Listing I] [DecidableEq I] [Numbered I]
    [Fintype J] [Address J] [Listing J] [DecidableEq J]
    [Fintype C] [Address C] [Listing C] [DecidableEq C]

theorem bands_eq (r : ℕ) : bands r = 3*r^16+2 := by
  rw [bands,Assemble.colours,← pow_mul]

omit [Address I] [Listing I] [DecidableEq I] [Numbered I] [Address J] [Listing J]
    [DecidableEq J] [Address C] [Listing C] [DecidableEq C] in
theorem small_card (h : Trial.Layout m r I J C) :
    limit (Fintype.card C)+limit (Fintype.card (C × Bool)) ≤ 2*limit (bands r*2) := by
  have he := h.colours
  rw [Fintype.card_prod,Fintype.card_bool,bands_eq]
  have := limit_mono (show Fintype.card C ≤ (3*r^16+2)*2 by omega)
  have := limit_mono (show Fintype.card C*2 ≤ (3*r^16+2)*2 by omega)
  omega

@[macro_inline] def runGearRaw (e : HardwareEC u k) (h : Trial.Layout m r I J C)
    (L : Badge m C) (hk : fee I+fee J+30 ≤ k)
    (hf : fee I+fee J+fee C ≤ 12) (hc : allowance m r k ≤ c) :
    EF (u.run h L.logical) c 512 := by
  have hu : fee (Keys.Short r)=3 := rfl
  have hb : fee (Fin (r^739))=1 := rfl
  have hs := small_card h
  unfold allowance at hc
  refine EF'.mono ((e.install h hk).solve L (pow_pos u.one _)
    (c:=c) ?_) le_rfl (by omega)
  unfold overhead
  rw [Fintype.card_fin]
  omega

set_option maxHeartbeats 260000 in
@[noinline, nospecialize] def runGearExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Gear d m r))
    (e : HardwareEC guarded.spec.machine k) (h : Trial.Layout m r I J C)
    (L : Badge m C) (hk : fee I+fee J+30 ≤ k)
    (hf : fee I+fee J+fee C ≤ 12) (hc : allowance m r k ≤ c)
    (height : K → ℕ) (data : Storage (Trial.Input d m I J) K) :=
  (runGearRaw e h L hk hf hc).run height data

@[noinline, nospecialize] def runGearJob (guarded : Guard (Gear d m r))
    (e : HardwareEC guarded.spec.machine k) (h : Trial.Layout m r I J C)
    (L : Badge m C) (hk : fee I+fee J+30 ≤ k)
    (hf : fee I+fee J+fee C ≤ 12) (hc : allowance m r k ≤ c) :
    EF (guarded.spec.machine.run h L.logical) c 512 :=
  { run := fun height data => runGearExec guarded e h L hk hf hc height data
    ok := (runGearRaw e h L hk hf hc).ok
    same := (runGearRaw e h L hk hf hc).same }

@[macro_inline] def runGear (e : HardwareEC u k) (h : Trial.Layout m r I J C)
    (L : Badge m C) (hk : fee I+fee J+30 ≤ k)
    (hf : fee I+fee J+fee C ≤ 12) (hc : allowance m r k ≤ c) :
    EF (u.run h L.logical) c 512 :=
  Guard.call (P:=fun g : Gear d m r =>
      HardwareEC g.machine k → EF (g.machine.run h L.logical) c 512)
    (fun g e => runGearJob g e h L hk hf hc)
    (Gear.mk u) e

end Rank2.Online.Batch
