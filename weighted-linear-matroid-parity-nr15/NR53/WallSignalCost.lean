import NR53.WallWiring

/-! Each flag and each coordinate of the contacted vectors is read explicitly. The entry program has constant cost even when both vectors have two nonzero coordinates. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Ladder.Wall
open Finset UMP.HI UMP.HI.Reverse UMP.HI.PhaseLink UMP.HI.PhaseLink.Reduced
open UMP.HI.Face.Stair UMP.HI.Face.Stair.Layout UMP.Dictionary
open Bands Ordinary
open Ordinary.HI.Capture
variable {F X : Type} [Field F] [DecidableEq F] {i j k l : ℕ} {ι : Type*}
open UMP.Shell.Chain UMP.Shell.Chain.Probe
open Static Static.Records Static.Records.Plan Static.Join

open NR53.Shell (addr)
open UMP.Shell.Border

namespace Router
variable (a : Router F) {i j : ℕ}

variable {g : X → Router F} {x y : X → ℕ}

theorem fixed_pos (h : Fixed F g) (u : Fixed F x) :
    Fixed F (fun i => pos (g i) (x i)) :=
  Fixed.by_test (u.lt h.fst.fst.fst) u (u.dec h.fst.fst.fst)

theorem fixed_number (h : Fixed F g) (u : Fixed F x) :
    Fixed F (fun i => numberAt (g i) (x i)) := by
  let z := h.snd.snd.fst.get u
  let r := h.fst.fst.fst
  let p := (Fixed.num 2).times r
  exact Fixed.by_test (u.lt r) ((Fixed.num 4).times
    ((z.fst.times (h.fst.fst.snd.inc (.num 2))).inc z.snd.fst))
    (Fixed.by_test (u.lt p) (((Fixed.num 4).times (u.dec r)).inc (.num 1))
      (Fixed.by_test (u.eq p) (.num 2) (.num 3)))

theorem fixed_owner (h : Fixed F g) (u : Fixed F x) :
    Fixed F (fun i => ownerAt (g i) (x i)) :=
  (h.snd.snd.fst.get (fixed_pos h u)).fst

theorem fixed_next (h : Fixed F g) (u : Fixed F x) :
    Fixed F (fun i => nextAt (g i) (x i)) := by
  let z := h.snd.snd.fst.get (fixed_pos h u)
  exact (Fixed.num 4).times
    ((z.fst.times (h.fst.fst.snd.inc (.num 2))).inc (z.snd.fst.inc (.num 1)))

theorem fixed_vec (h : Fixed F g) (u : Fixed F x) : Fixed F (fun i => vec (g i) (x i)) :=
  h.snd.snd.snd.snd.fst.get u

theorem fixed_contact (h : Fixed F g) (u : Fixed F x) (v : Fixed F y) :
    Fixed F (fun i => contact (g i) (x i) (y i)) :=
  fixed_sample (f := fun i j => sample (vec (g i) (y i)) (skew (g i).2.1 j)) (fixed_vec h u)
    (fun j hj => fixed_sample (f := fun i => skew (g i).2.1 (j i)) (fixed_vec h v)
      (fun _ t => fixed_skew h.snd.fst hj t))

theorem fixed_exit (h : Fixed F g) (u : Fixed F x) : Fixed F (fun i => exit (g i) (x i)) :=
  (u.lt h.fst.fst.fst).neg.both (u.lt ((Fixed.num 2).times h.fst.fst.fst))

theorem fixed_level (h : Fixed F g) (u : Fixed F x) :
    Fixed F (fun i => level (g i) (x i)) :=
  (h.snd.snd.fst.get (fixed_pos h u)).snd.fst.dec (.num 1)

theorem fixed_follow (h : Fixed F g) (u : Fixed F x) (v : Fixed F y) :
    Fixed F (fun i => follow (g i) (x i) (y i)) :=
  (((u.lt h.fst.fst.fst).both (fixed_exit h v)).both
    ((fixed_owner h v).eq (fixed_owner h u))).both
      (((fixed_level h v).inc (.num 1)).eq (fixed_level h u))

theorem fixed_extra (h : Fixed F g) (u : Fixed F x) :
    Fixed F (fun i => extra (g i) (x i)) :=
  (u.lt h.fst.fst.fst).both ((fixed_level h u).eq (.num 0)).neg

theorem fixed_signal (h : Fixed F g) (u : Fixed F x) (v : Fixed F y) :
    Fixed F (fun i => signal (g i) (x i) (y i)) := by
  let r := (Fixed.num 2).times h.fst.fst.fst
  let x₀ := h.snd.snd.snd.fst.get (fixed_pos h u)
  let y₀ := h.snd.snd.snd.fst.get (fixed_pos h v)
  let first := (u.lt h.fst.fst.fst).both x₀.snd
  let second := (v.lt h.fst.fst.fst).both y₀.snd
  let e := fixed_exit h u
  let f := fixed_exit h v
  let skip := ((((e.both f).both x₀.fst).both ((fixed_owner h u).eq
    (fixed_owner h v))).either ((e.both x₀.snd).both (v.eq r))).either
      ((u.eq r).both (f.both y₀.snd))
  let ok := ((u.eq (r.inc (.num 1))).either (v.eq (r.inc (.num 1))))
  exact ok.branch (.lit 0) ((fixed_extra h u).branch
    ((fixed_follow h u v).branch (.lit 1) (.lit 0)) ((fixed_extra h v).branch
      ((fixed_follow h v u).branch (.lit (-1)) (.lit 0)) (first.branch
        ((v.eq r).branch (.lit 1) (.lit 0)) (second.branch
          ((u.eq r).branch (.lit (-1)) (.lit 0)) (skip.branch (.lit 0) (fixed_contact h u v))))))

end Router

end NR53.Ladder.Wall
