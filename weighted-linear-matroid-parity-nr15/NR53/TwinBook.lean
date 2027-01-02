import NR53.MinorRows
import NR53.ReelRemap
import UMP.WallTwinTransfer

/-! Restoring multiple rows that share one profile. First put one incident edge with live opposite row at every addressed representative. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Transfer
open Reel NR53.Topology UMP.Shell UMP.Shell.TreeTransfer UMP.Restore
variable {X F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}

open UMP.Shell.TreeTransfer.Twins
variable {P Q C : Type}

def code (c : C → ℕ) (q : Q → ℕ) (e : Edge C Q) : Quad :=
  ((c e.x,c e.y),q e.i,q e.j)

def book (c : C → ℕ) (q : Q → ℕ) (l : List (Edge C Q)) :=
  Reel.image emptyQuad (code c q) l

def sw (t : Quad) : Quad := (t.1,t.2.2,t.2.1)
theorem fixed_sw : Fixed F sw :=
  Fixed.var.fst.pair (Fixed.var.snd.snd.pair Fixed.var.snd.fst)

abbrev Register := Mem (Opt Quad)

structure Roster where
  Q : Type
  C : Type
  [de : DecidableEq Q]
  c : C → ℕ
  q : Q → ℕ
  uniq : Function.Injective q
  active : Q → Bool
  marks : Mem Bool
  entry : ∀ i, marks (q i) = active i
  l : List (Edge C Q)

attribute [instance] Roster.de

namespace Roster
variable (r : Roster)

def raw := (r.marks,book r.c r.q r.l)
def cost : ℝ := (r.l.length:ℝ)+1
def table (l : List (Edge r.C r.Q)) : Register :=
  encode r.q (false,emptyQuad) (fun i => option emptyQuad (code r.c r.q)
    (Twins.register r.active l i))
def finish := r.table (oriented r.l)

theorem lookup (u : r.Q) :
    r.finish (r.q u) = option emptyQuad (code r.c r.q) (Twins.register r.active (oriented r.l) u) :=
  by unfold finish table; rw [Reel.lookup r.uniq]

theorem update (e : Edge r.C r.Q) (l : List (Edge r.C r.Q)) :
    r.table (e::l) = if r.marks (r.q e.j)
      then store (r.table l) (r.q e.i) (true,code r.c r.q e) else r.table l := by
  simp only [table,Twins.register,r.entry]
  split
  · let f := Twins.register r.active l
    have b : (fun x => option emptyQuad (code r.c r.q)
        (Function.update f e.i (some e) x)) =
        Function.update (fun x => option emptyQuad (code r.c r.q) (f x)) e.i
          (true,code r.c r.q e) := by
      funext x
      by_cases h : x = e.i <;> simp [h,option]
    rw [b,Reel.write r.uniq]
  · rfl

theorem low : Budget cost := fun _ => by simp [cost]

theorem both : Paid F raw (fun r => book r.c r.q (oriented r.l)) cost := by
  have p : Paid F raw (fun r => book r.c r.q (r.l.map flip)) cost := by
    apply Reel.map (l := l) (f := fun i => code i.c i.q) (d := fun _ => emptyQuad)
      (m := fun _ => flip) (e' := fun i => code i.c i.q)
      low (fun _ => by simp [cost]) Paid.input.snd fixed_emptyQuad
      (Fixed.var.snd.seq fixed_sw)
    exact fun _ _ _ => rfl
  apply ((Paid.input.snd.pair p).seq (paid_concat _ _ low
    (fun i => by simp [raw,cost,book]))).congr
  intro i
  exact concat_eq

end Roster

end NR53.Transfer
