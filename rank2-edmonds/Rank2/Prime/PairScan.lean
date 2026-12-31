import Rank2.Prime.PatternScan

/-! Local validity of the shifted table is checked on ordered pairs. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

open Rank2.Internal.Cut (AddrV SelectV Track Mask PrimeReply)
open Rank2.Internal.Star (TableW)
open Frag
variable {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {m d h w n l N L : ℕ}
    {A B D : Wire} {x : A K} {y : B K} {W Z : Cells m K}
    {z : Fin d → K} {s : Support m} {o i j k : Fin m}
variable {T : Tariff m} {U V : Prop} {p q : Code A (PrimeReply m)} {r : PrimeReply m K}
variable {E : Supply d m} {need : Bool}
open Atomic
namespace Scan
open BoolMM Star.Scout

open Numeric

def violation (i j : Fin m) : Code (WeightInput d m) Flag :=
  let Y : Code (WeightInput d m) (TableW m) := .snd
  let a := Code.addr (A := WeightInput d m) i
  let b := Code.addr (A := WeightInput d m) j
  either (edge Y a a) (either (opposite (.isZero (.add (getH Y b a) (getH Y a b))))
    (both (edge Y a b) (either (different (getR Y a b) (getP Y b a))
      (opposite (.isZero (.add (getQ Y b a) (getQ Y a b)))))))

theorem violation_ok (hr : Ready g h z W) (i j : Fin m) :
    Tests g (violation i j) (z,W) (¬PairOK W i j) 512 (roof 512 h) := by
  apply Atomic.test hr.input
  · simp only [violation,either,both,opposite,Atomic.different,getP,getR,getQ,getH,edge,box,Code.get,
      Code.atIdx,Code.add,Code.sub,cap]
    decide
  rw [violation,val_either,edge_iff,val_either,val_opposite,val_isZero,val_add,
    val_both,edge_iff,val_either,different_iff,val_opposite,val_isZero,val_add,
    decide_eq_true_eq,decide_eq_true_eq]
  change H W i i ≠ 0 ∨ ¬H W j i + H W i j = 0 ∨ Edge W i j ∧
    (R W i j ≠ P W j i ∨ ¬Q W j i + Q W i j = 0) ↔ _
  rw [←eq_neg_iff_add_eq_zero,←eq_neg_iff_add_eq_zero,PairOK]
  tauto

def pairs (E : Supply d m) : Task d m :=
  Frag.seek (fun u : Fin m × Fin m => violation u.1 u.2)
    (fun u => triple u.1 u.2 u.2) (pass E.o)

theorem pairs_ok (E : Supply d m) (hr : Ready g h z (clean W)) :
    Executes T g h 2 (pairs E) (z,clean W) (Check (clean W) 3 (Standard (clean W))) := by
  apply Executes.find (n := 1) (P := fun v => ¬PairOK (clean W) v.1 v.2)
    (fun v => violation_ok hr v.1 v.2) (by decide) (count_two m)
  · exact fun v hh => three v.1 v.2 v.2 le_rfl (fun _ hm hi hj _ => hh (mute_pair hm hi hj))
  intro hn
  exact accept E.o (Numeric.standard (fun i j => not_not.mp (hn (i,j))))

def intact (E : Supply d m) : Task d m := chain (pairs E) (enrich E)

theorem intact_ok (ha : Available E T true) {t : K} (hr : Ready g h z (shift W k t))
    (hg : Naji.Prime (Edge W)) (hf : Full W) (hc : Good W k t) :
    Executes T g h 23 (intact E) (z,shift W k t) (Check (shift W k t) 3 (Rich (shift W k t))) := by
  apply then_check (L := 20) (pairs_ok E hr)
  intro hw
  obtain ⟨he,hf'⟩ := hc.kept.full hw hf
  exact enrich_ok ha hr hw (by rw [he];exact hg) hf'

end Scan

end Rank2.Prime
