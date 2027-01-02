import NR53.Explore

/-! On first reaching the destination, add one forest edge and put its outgoing arcs on the stack. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Topology
open Finset Reel UMP.Shell UMP.Shell.TreeBasis UMP.Shell.TreeBasis.Planner
variable {X F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}

def current (u : Stack) := head u.2.1
def marked (u : Stack) := u.2.2.1 (current u).2
def remaining (u : Stack) := pop clear u.2.1
def following (u : Stack) := u.1.2 (current u).2
def touch (u : Stack) : Color :=
  (store u.2.2.1 (current u).2 true,push (current u).swap u.2.2.2)

def next (u : Stack) : Stack :=
  if marked u then (u.1,remaining u,u.2.2)
  else (u.1,concat (following u) (remaining u),touch u)

def fee (u : Stack) : ℝ := if marked u then 1 else (following u).1 + (1 : ℝ)

theorem fee_one : Budget fee := by
  intro u;unfold fee;split <;> simp

theorem fixed_clear : NR53.Fixed F (fun _ : X => clear) := (Fixed.num 0).pair (.num 0)

theorem paid_next : Paid F id next fee := by
  let x := NR53.Fixed.var (F := F) (X := Stack)
  have v := fixed_head x.snd.fst
  have m : NR53.Fixed F marked := x.snd.snd.fst.get v.snd
  have q : NR53.Fixed F remaining := fixed_pop fixed_clear x.snd.fst
  have b : NR53.Fixed F following := x.fst.snd.get v.snd
  have p : NR53.Fixed F touch := (x.snd.snd.fst.put v.snd (.bit true)).pair
    (fixed_push (v.snd.pair v.fst) x.snd.snd.snd)
  apply Paid.split fee_one (m.paid _ fee_one)
  · exact ((x.fst.pair (q.pair x.snd.snd)).paid (fun i : {u // marked u = true} => i.val) (fun i => fee_one i.val)).congr
      (fun i => (ite_eq_left i.property).symm)
  · let a := fun i : {u // marked u ≠ true} => i.val
    have h : Budget (fun i => fee (a i)) := fun i => fee_one _
    have c := ((b.pair q).paid a h).seq (paid_concat _ _ h (by
      intro i; rw [fee,ite_eq_right i.property];exact le_add_of_nonneg_right zero_le_one))
    exact ((x.fst.paid a h).pair (c.pair (p.paid a h))).congr
      (fun i => (ite_eq_right i.property).symm)

namespace Scene
variable (g : Scene) (s : g.StateAt) (p : g.Point) (l : List g.Point)

theorem skip (h : p.dst ∈ seen s) :
    next (g.form (p::l) s) = g.form l s ∧ fee (g.form (p::l) s) = 1 := by
  have b : marked (g.form (p::l) s) = true := by
    simpa only [marked,current,form,color,raw,head_cons,pair] using (g.test _ _).mpr h
  rw [next,fee,b,ite_eq_left rfl,ite_eq_left rfl]
  simp only [remaining,form,raw,pop_cons,and_self]

theorem explore (h : p.dst ∉ seen s) :
    next (g.form (p::l) s) = g.form (outgoing g.ps p.dst ++ l) (visit s p) ∧
    fee (g.form (p::l) s) = ((outgoing g.ps p.dst).length:ℝ)+1 := by
  have b : marked (g.form (p::l) s) ≠ true := by
    simpa only [marked,current,form,color,raw,head_cons,pair] using mt (g.test _ _).mp h
  rw [next,fee,ite_eq_right b,ite_eq_right b]
  simp only [remaining,form,following,touch,current,raw,
    head_cons,pop_cons,pair,g.read,g.new_color,concat_eq,length]
  constructor <;> trivial
end Scene

end NR53.Topology
