import NR53.WallSlotRead

/-! Constant-cost instructions for one row descriptor, using handles for arrays of support labels. -/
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

variable {u : X → Atlas F} {x : X → ℕ}

theorem fixed_missing : Fixed F (fun _ : X => missing F) := fixed_silent.snd
theorem fixed_nullMark : Fixed F (fun _ : X => nullMark) :=
  (Fixed.bit false).pair ((Fixed.num 0).pair ((Fixed.num 0).pair (.num 0)))
theorem fixed_nullDesc : Fixed F (fun _ : X => nullDesc F) :=
  ((Fixed.num 0).pair ((Fixed.num 0).pair ((Fixed.num 0).pair (Fixed.num 0).empty))).pair
    (((Fixed.bit false).pair (.bit false)).pair ((fixed_missing.pair (.num 0)).pair
      (fixed_missing.pair (.num 0))))

theorem fixed_tipIndex (w : Fixed F u) (i : Fixed F x) :
    Fixed F (fun j => tipIndex (u j) (x j)) :=
  (fixed_ticket w.fst (fixed_socket w i)).fst.dec (.num 1)

theorem fixed_rootLevel (w : Fixed F u) (i : Fixed F x) :
    Fixed F (fun j => rootLevel (u j) (x j)) :=
  (w.snd.snd.get (fixed_tipIndex w i)).clip

theorem fixed_atNode (w : Fixed F u) (i : Fixed F x) :
    Fixed F (fun j => atNode (u j) (x j)) :=
  fixed_basePoint (fixed_tagAt w i) (.lit 1)

theorem fixed_localLine (w : Fixed F u) (i : Fixed F x) :
    Fixed F (fun j => localLine (u j) (x j)) := by
  let a := (Fixed.num 2).times i
  let b := a.inc (.num 1)
  exact (a.pair ((Fixed.num 1).pair ((Fixed.num 1).pair i.empty))).pair
    (((Fixed.bit false).pair (.bit false)).pair
      (((fixed_atNode w a).pair (w.snd.snd.get a).clip).pair
        ((fixed_atNode w b).pair (w.snd.snd.get b).clip)))

theorem fixed_descriptor {v : X → Job F} {m : X → Mark} (g : Fixed F v) (f : Fixed F m) :
    Fixed F (fun j => descriptor (v j) (m j)) := by
  let w := g.fst.fst.fst
  let x := g.fst.snd
  let j := f.snd.fst
  let k := f.snd.snd.fst
  let i := f.snd.snd.snd
  let z := fixed_socket w j
  let q := (fixed_rootLevel w j).inc k
  let b := fixed_member w j (fixed_tipIndex w x)
  let a := (k.eq (.num 1)).by_test (b.branch fixed_missing (fixed_atNode w z)) fixed_missing
  let t := (g.snd.fst.get z).get k
  let e := ((t.fst.eq (.num 0)).by_test fixed_silent (t.snd.get i)).snd
  let r := (((Fixed.num 2).times (fixed_clock w x)).inc (.num 2)).dec q
  let p := (((Fixed.num 2).times j).inc (.num 1)).pair
    (k.pair (((g.snd.snd.get z).get k).get i))
  exact f.fst.branch (p.pair (((Fixed.bit true).pair b).pair
    ((a.pair r).pair (e.pair q)))) (fixed_localLine w j)

end NR53.Ladder.Wall
