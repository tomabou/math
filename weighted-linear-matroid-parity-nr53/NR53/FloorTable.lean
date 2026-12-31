import NR53.MinTable
import NR53.ProbeGap

/-! Batched extraction of the maximal integer widths. Trial answers
are addressed by original unit index. The cap is zero off the chosen
sites; the gate horizon equals twice the supplied M. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Locations
open Finset Wedge Skew Skew.Hubs Ordinary
variable {F : Type} [Field F] {r p e v : ℕ} {A : Mat F r p}
  {w : Fin p → ℤ} {D : Prices r e} {G : Locations r e v}
  {B J : Selection p} {S T : Selection r} {k : Fin v} {d : ℕ}
  {b : Fin v → ℕ} {f : ↥S → ℤ}

/-- Number of units, sites, half horizon, then live mask, location,
original unit price, site cap, and terminal reports. -/
abbrev Limits := (ℕ × ℕ × ℕ) × Mem Bool × Mem ℕ × Mem ℤ × Mem ℕ × Mem (Bool × ℤ)

namespace Limits
def cap (x : Limits) := x.2.2.2.2.1
def gap (x : Limits) (i : ℕ) :=
  (x.2.2.2.2.2 i).2 - 2*(x.1.2.2:ℤ) - 2*(x.2.2.2.1 i + x.cap (x.2.2.1 i))
def term (x : Limits) (k i : ℕ) :=
  if x.2.1 i && decide (x.2.2.1 i = k)
  then (4*(x.cap k:ℤ) + x.gap i).toNat / 4 else x.cap k
def values (x : Limits) :=
  tab 0 x.1.2.1 (fun k => leastTime (x.cap k) x.1.1 (x.term k))

structure Maps (x : Limits) (G : Locations r e v) (S : Selection r)
    (b : Fin v → ℕ) (f : ↥S → ℤ) : Prop where
  rows : x.1.1 = r
  count : x.1.2.1 = v
  live : ∀ i : Fin r, x.2.1 i.val = true ↔ i ∈ S
  site : ∀ i : Fin r, x.2.2.1 i.val = (G.site i).val
  bound : ∀ k : Fin v, x.cap k.val = b k
  gap : ∀ i : ↥S, x.gap i.val.val = f i

variable {x : Limits}
theorem rows_iff (y : Maps x G S b f) (t : 0 < d) :
    d ≤ x.values k.val ↔ G.floorTest S f b k d := by
  rw [values,tab_in _ _ (show k.val < x.1.2.1 by rw [y.count]; exact k.isLt),
    y.bound,y.rows,least_iff]
  refine and_congr_right fun u => ?_
  constructor
  · intro a i q
    have z := a i.val.val i.val.isLt
    rw [term,(y.live i.val).mpr i.property,y.site,q,y.bound] at z
    simp only [decide_eq_true_eq,Bool.and_eq_true,↓reduceIte,and_self,y.gap i] at z
    omega
  · intro a i q
    let j : Fin r := ⟨i,q⟩
    rw [term,y.bound]
    split
    next m =>
      rw [Bool.and_eq_true,decide_eq_true_eq] at m
      obtain ⟨p,w⟩ := m
      let l : ↥S := ⟨j,(y.live j).mp p⟩
      have s : G.site j = k := Fin.ext ((y.site j).symm.trans w)
      have h := a l s
      have c : x.gap i = f l := y.gap l
      rw [c]
      omega
    · exact u

theorem cost [DecidableEq F] {I : Type*} {W : I → ℝ} (x : I → Limits)
    (h : Budget W) (l : ∀ i, ((x i).1.2.1:ℝ)*((x i).1.1+1:ℝ) ≤ W i) :
    Paid F x (fun i => (x i).values) W := by
  have u := Fixed.var (F := F) (X := Limits)
  have a := Fixed.var (F := F) (X := Limits × ℕ)
  have z := Fixed.var (F := F) (X := (Limits × ℕ) × ℕ)
  have w := z.fst.fst
  have i := z.snd
  have j := z.fst.snd
  have p := w.snd.snd.fst.get i
  have b := w.snd.snd.snd.snd.fst
  have q := w.snd.snd.snd.snd.snd
  have r := (w.snd.snd.snd.fst.get i).plus (b.get p).asInt
  have c := ((q.get i).snd.minus ((Fixed.num 2).scale w.fst.snd.snd.asInt)).minus
    ((Fixed.num 2).scale r)
  have t := (w.snd.fst.get i).both (p.eq j)
  have v := (((Fixed.num 4).scale (b.get j).asInt).plus c).clip.quot (.num 4)
  exact u.fst.snd.fst.minTable u.fst.fst (a.fst.snd.snd.snd.snd.fst.get a.snd)
    (t.branch v (b.get j)) x h l

end Limits
end NR53.Locations
