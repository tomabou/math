import NR15.Root.CarrierFill

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Carrier
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Vault Wires
variable {X F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {l m n j k a : ℕ} {s : Stack} {T : Finset ℕ}
    {A B : Mem F} {y : Wires.Result F} {v : Wires.Schedule F}
variable {S U Q : Finset I} {e : I → ℕ} {χ : I → Bool}
    {W : Flag.Sequence I F} {h : I → I} {K : Matrix I I F}
    {α : Bool} {f g : I → F} {ρ : I → ℕ} {Z : ℕ}
variable {U₀ V₀ : Grid F} {q p : ℕ} {d : Port.Factors F}
variable {C : Mem (ℕ × Wires.Result F)} {h₀ : ℕ → Finset I → Prop} {r t : ℕ}
variable {z : Notes F} {doA : Bool}

variable (u : Legal e χ m Z z.1.2 z.1.1 k p q)
include u

theorem refill_right (s : Stack) (doA : Bool) (d : Port.Factors F) :
    ∃ V, (fillR F).Runs (refill m s doA d z) V (fee m (Port.width d) s doA Z p q) ∧
      Shown e χ m (Port.width d) (control e m) z.1.2 z.1.1 (Port.right d) V := by
  obtain ⟨V,a,b⟩ := u.aux (Port.width d) (Port.right d)
  have ub : 0 < fee m (Port.width d) s doA Z p q := by unfold fee; omega
  have c : (Port.width d+1)*(m+1)+1 ≤ fee m (Port.width d) s doA Z p q := by unfold fee; omega
  exact ⟨V,⟨(refill m s doA d z,cutGrid m (Port.width d) (Port.right d)),⟨rfl,rfl,c⟩,
    _,⟨rfl,ub⟩,Job.mono _ a.run (by unfold fee;omega)⟩,b⟩

theorem refill_done (bs : Base e χ m s (Port.base d) h₀)
    (h : doA ≠ true → Shown e χ m m h₀ z.1.2 z.1.1 (Port.base d) z.2.1) :
    ∃ z', (fill F).Runs (refill m s doA d z) z' (fee m (Port.width d) s doA Z p q) ∧
      z'.1 = z.1 ∧ Ready e χ m Z h₀ d z' k p q := by
  obtain ⟨A,x,v⟩ := refill_base u bs h
  obtain ⟨R,y,w⟩ := refill_right u s doA d
  let r := refill m s doA d z
  exact ⟨(z.1,A,R),⟨(r,A),⟨rfl,x⟩,((r,A),R),⟨rfl,y⟩,rfl,(fillA F).pos x⟩,rfl,u,v,w⟩

abbrev Input (F : Type) := ((ℕ × ℕ) × Stack) × Notes F × ℕ × Wires.Result F

def input (m t : ℕ) (s : Stack) (z : Notes F) (a : ℕ) (y : Wires.Result F) : Input F :=
  (((m,t),s),z,a,y)

def extendFee (x : Input F) :=
  sweepFee x.2.2.2 x.1.1.1 x.1.2 + spreadFee x.2.2.2 x.1.1.2

def extra (x : Input F) :=
  append x.1.1.1 x.1.1.2 x.1.2 x.2.1 x.2.2.1 x.2.2.2

omit u in
theorem quick_extra : Quick F extendFee (extra (F:=F)) := by
  have a := quick_sweep.compose
    (show Fixed F (fun x : Input F =>
      (((x.2.2.2,x.2.2.1),x.1.1.1,x.1.2),x.2.1.2.1)) by circuit)
  have b := quick_spread.compose
    (show Fixed F (fun x : Input F =>
      (((x.2.2.2,x.2.2.1),x.1.1.2,x.1.2),x.2.1.2.2)) by circuit)
  refine Quick.pair (f:=fun x : Input F => (x.2.1.1.1+1,store x.2.1.1.2 x.2.1.1.1 (x.2.2.1,x.2.2.2))) (Quick.fixed _ (by circuit)) (Quick.pair ?_ ?_)
  · exact Paid.mono a (fun x => by simp [extendFee])
  exact Paid.mono b (fun x => by simp [extendFee])

omit u in
theorem extra_fee (m t : ℕ) (s : Stack) (z : Notes F) (a : ℕ) (b : Sized χ S y Z) :
    extendFee (input m t s z a y)+1 ≤ rate m (s.1+t+1) Z S.card (dark χ S).card := by
  have c := (b.sweep m s)
  have d := (b.spread t)
  have r : rate m (s.1+t+1) Z S.card (dark χ S).card =
      rate m s.1 Z S.card (dark χ S).card + rate 0 t Z S.card (dark χ S).card := by
    unfold rate; ring
  rw [r,extendFee,input]
  dsimp only
  omega

end NR15.Root.Carrier
