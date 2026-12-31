import NR53.SparseClasses
import NR53.ReelScatter

/-! The label directory and the map back to the first physical position can both be filled in linear time. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Transfer
open Reel NR53.Topology UMP.Shell UMP.Shell.TreeTransfer UMP.Restore
variable {X F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}

open UMP.Shell.TreeTransfer.Twins
variable {P Q C : Type}

open Beta TreeBasis

namespace Partition
variable (p : Partition)

def tag (q : p.Q) := p.addr (p.rep q)
def root (u : p.P) := p.tag (p.label u)
def back := scatter 0 p.addr p.root p.ps

theorem got (u : p.P) : p.back (p.addr u) = p.root u :=
  scatter_get ⟨u,p.full _,rfl⟩ (fun _v _ e => congrArg _ (p.inj e))

theorem low : Budget cost := fun _ => by simp [cost]
theorem cap : (p.ps.length:ℝ) ≤ p.cost := by simp [cost]

theorem paid_store : Paid F raw store cost := by
  apply Reel.linear (l := ps) (d := fun _ => 0) (f := addr) (r := index)
    low cap Paid.input.snd
  · apply (((Fixed.bit false).pair (.num 0)).empty.paid _ low).congr
    intro i
    funext j
    simp [index,option,lookup]
  let z := Fixed.var (F := F) (X := (Mem ℕ × Data ℕ) × ℕ × Mem (Opt ℕ))
  apply ((z.snd.snd.put (z.fst.fst.get z.snd.fst)
    ((Fixed.bit true).pair z.snd.fst)).paid _ (fun _ => le_rfl)).congr
  intro j
  simp only [raw,j.1.read,next]

def source := (p.raw,p.store)
theorem paid_back : Paid F raw back cost := by
  let z := Fixed.var (F := F) (X := ((Mem ℕ × Data ℕ) × Mem (Opt ℕ)) × ℕ)
  apply (Paid.input.pair paid_store).seq
  apply paid_scatter (l := ps) (d := fun _ => 0) (f := addr) (a := source)
    (b := addr) (g := root) low cap Paid.input.fst.snd (Fixed.num 0)
    z.snd (z.fst.snd.get (z.fst.fst.fst.get z.snd)).snd (fun _ _ _ => rfl)
  intro i p _
  simp only [source,raw,i.read]
  exact congrArg Prod.snd (i.used (i.label p))

end Partition

end NR53.Transfer
