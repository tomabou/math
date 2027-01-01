import FastLDMI.Audit.CellOrigin.Replay

/-!
# Installation and all prefixes of its upward traversal
-/

open LDMI Matrix
namespace FastLDMI.Audit.CellOrigin
open Arbor Unroll Tier Tier.Install Pulse

noncomputable section
variable {V K A : Type} [DecidableEq V] [Field K] {k m : ℕ}

variable (d : Axis V) (e : V ≃ Fin m) (F : Stream.Jobs V K k)
    (v : Reform.Archive K k m)

def stage (i : Fin k) : Instruction V K :=
  .install e (F i).item.scope (F i).item.len (v.plan.step i).hub (v.plan.step i).norm

theorem replace_exact (X : Matrix V V K) (i : Fin k) (y : Stripe V K) :
    let r := Install.replace d e F v X i (base X y)
    let p := stage e F v i
    r.val = base X (p.apply d X y) ∧
    r.time + 11 = p.ticks d X y := by
  dsimp only
  constructor
  · rfl
  simp only [Install.replace,base,stage,Instruction.ticks,Instruction.control,
    Instruction.marks,Instruction.fees,Instruction.children,Instruction.hub,Instruction.parent,
    Instruction.row,Instruction.length,held,bind_time,ref_time,ref_val,Pulse.read,
    View.attach_time]
  omega

theorem install_prefix (X : Matrix V V K) (y : Stripe V K) (n : ℕ) (h : n ≤ k) :
    let r := play d e F v X (base X y) n h
    ∃ (z : Stripe V K) (t : ℕ),
      History d X y n z t ∧ r.val = base X z ∧ r.time = 5 + t := by
  induction n with
  | zero => exact ⟨y,0,.seed,rfl,rfl⟩
  | succ n ih =>
    let i : Fin k := ⟨n,h⟩
    obtain ⟨z,t,h₀,x,b⟩ := ih (Nat.le_of_succ_le h)
    obtain ⟨r,w⟩ := replace_exact d e F v X i z
    refine ⟨_,_,h₀.append (stage e F v i),?_⟩
    dsimp only
    rw [play, bind_val, verified_val, bind_val, bind_time, verified_time, bind_time, x,b]
    constructor
    · exact r
    simp only [Pulse.lt,Pulse.minus]
    change _ + (5 + 1 + (5 + t + 1 + (Install.replace d e F v X i (base X z)).time)) = _
    omega

theorem root_receipt (x : Store V K) :
    let M := Pulse.fill d d (Pulse.cell x.B)
    Dense d M ∧ (surface d x).val = x ∧
      (surface d x).val.B = M.val ∧ (surface d x).time = M.time + 12 := by
  refine ⟨fill_dense _ _,surface_val _ _,rfl,?_⟩
  simp only [surface,bind_time,ref_time,ref_val]
  omega

variable [DecidableEq K]

/-- Both initial grids are paid for. Every new internal node of the
replay reads from the first, independently of previous nested nodes.
The returned root is physically tabulated again. -/
theorem sealed_exact (mate : V → V) (x : Traverse.State V K) (D : Finset V) (θ : V → V) :
    let G := grid d e v.log.contacts false
    let u := place d mate x D θ G.val G.val
    let y := stripe u.val.2
    let r := Install.sealed d mate x e F v D θ
    Dense d G ∧ u.val.2 = base G.val y ∧
    ∃ (z : Stripe V K) (t : ℕ) (M : Pulse (Matrix V V K)),
      History d G.val y k z t ∧ Dense d M ∧
      r.val = (u.val.1,base G.val z) ∧ r.val.2.B = M.val ∧
      r.time = 21 + G.time + G.time + u.time + (5+t) + (M.time+12) := by
  let G := grid d e v.log.contacts false
  let u := place d mate x D θ G.val G.val
  let y := stripe u.val.2
  have a : u.val.2 = base G.val y := rfl
  obtain ⟨z,t,h,w,b⟩ := install_prefix d e F v G.val y k le_rfl
  rw [← a] at w b
  obtain ⟨c,f,j,g⟩ := root_receipt d (base G.val z)
  refine ⟨fill_dense _ _,a,z,t,_,h,c,?_⟩
  dsimp only
  simp only [Install.sealed,bind_val,bind_time,ref_val,ref_time,Pulse.fst,Pulse.snd, Pulse.join]
  rw [w,b,g]
  refine ⟨?_,j,by omega⟩
  rw [f]

end
end FastLDMI.Audit.CellOrigin
