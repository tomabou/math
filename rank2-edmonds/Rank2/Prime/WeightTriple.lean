import Rank2.Prime.WeightScan

/-! Directly searching a family of triples specified by three constant-time random-access functions. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

open Rank2.Internal.Cut (AddrV SelectV Track Mask)
open Rank2.Internal.Star (TableW)
open Frag
variable {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {m d h w : ℕ}
    {A B : Wire} {x : A K} {W : Cells m K}
namespace Weight
open Atomic
variable {i j k v : Fin m} {p : Fin m → Fin m} {z : Fin d → K}
open Rank2.Internal.Star.Scout
open BoolMM
variable {r : Rule} {q : Gate} {L : Library d m} {B₀ : Polynomial ℕ}

variable {I : Type} [Fintype I] [Online.Numbered I] {Y : Code A (TableW m)}
    {a b c : I → SelectV A m} {T : Prop}

def frame := 128
def charge := 65536

theorem cap_bad {a b c : SelectV A m} (hy : cap Y ≤ frame) (ha : cap a ≤ frame)
    (hb : cap b ≤ frame) (hc : cap c ≤ frame) (r : Rule) :
    cap (Atomic.bad Y a b c r) ≤ charge := by
  unfold frame at *
  cases r <;> simp only [ne,Atomic.bad,both,either,opposite,far,edge,angleF,firstF,getGap,getP,getH,getR,box,Bridge.Scene.same,Code.get,Code.atIdx,Code.add,Code.mul,Code.sub,cap,charge] <;> omega

theorem cap_found {a b c : SelectV A m} (ha : cap a ≤ frame)
    (hb : cap b ≤ frame) (hc : cap c ≤ frame) :
    cap (success a b c) ≤ charge := by
  unfold frame at *
  simp only [success,cap,charge]; omega

def sweep (Y : Code A (TableW m)) (a b c : I → SelectV A m)
    (r : Rule) (fallback : Code A (Result m)) :=
  Frag.seek (fun i => Atomic.bad Y (a i) (b i) (c i) r)
    (fun i => success (a i) (b i) (c i)) fallback

def sweepW (n w : ℕ) := n*(charge+1)+(charge+w)
def sweepH (h H : ℕ) := max (roof charge h) H

theorem sweep_ok {fallback : Code A (Result m)} {H : ℕ}
    (hx : Low g h A x) (hy : cap Y ≤ frame) (he : val Y x = W)
    (ha : ∀ i, cap (a i) ≤ frame) (hb : ∀ i, cap (b i) ≤ frame)
    (hc : ∀ i, cap (c i) ≤ frame)
    (hf : (∀ i, ¬r.Bad W (val (a i) x) (val (b i) x) (val (c i) x)) →
      Yields g fallback x (Report r W T) w H) :
    Yields g (sweep Y a b c r fallback) x (Report r W T)
      (sweepW (Fintype.card I) w) (sweepH h H) := by
  have ht (i : I) := test hx (cap_bad hy (ha i) (hb i) (hc i) r)
    ((bad_iff ..).trans (by rw [he]))
  refine Yields.seek (T := fun i => r.Bad W (val (a i) x) (val (b i) x) (val (c i) x))
    (fun i => (ht i).weaken le_rfl (le_max_left ..)) ?_ ?_
  · intro i hi
    have hr := cost hx (cap_found (ha i) (hb i) (hc i)) rfl
    exact ⟨_,hr.weaken (Nat.le_add_right ..) (le_max_left ..),fun _ => hi,
      fun he' => Bool.noConfusion he'⟩
  intro hn
  exact (hf hn).weaken (Nat.le_add_left ..) (le_max_right ..)

theorem stop (g : Gauge K) (x : A K) (o : Fin m) (r : Rule) (W : Cells m K) (h : T) :
    Yields g (word false o o o) x (Report r W T) 4 0 :=
  ⟨_,word_ok ..,fun h => Bool.noConfusion h,fun _ => h⟩

omit [DecidableEq K] in
theorem finish {y : Result m K}
    (h : Report r W (∀ i j k, ¬r.Bad W i j k) y) : Found (r.Bad W) y := h

end Weight

end Rank2.Prime
