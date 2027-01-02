import NR15.Root.DisplayRouteAt

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Display
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Hall Pipe
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
  {ι : I → ℕ} {χ : I → Bool} {W S U : Finset I} {K : Matrix I I F}
  {x y : I} {f : I → F} {h : I → I} {ρ : I → ℕ} {u : Flag.Note I F}
  {L N : Flag.Sequence I F} {A : Wires.Result F} {e : ℕ → Role I F}
  {B C : Gate.Board} {D : Port.Factors F} {z z' : Carrier.Notes F}
  {R V T H J E P : Finset ℕ} {i j k l m n a t b : ℕ} {r g : ℕ → ℕ}
open Carrier
variable {α β : Bool}  {p q Z : ℕ}

variable {Y : Cards F} {s : Stack} {G : Lamps} {X₀ : Rotor F}

theorem old_in (u : i ∈ Gate.rows (steer X₀)) :
    Gate.existsAt X₀.1.1.1 i X₀.2.1.2.1 = true := by
  have k := (in_steer.mp u).2
  simp only [hold,turn,isOld,Bool.or_eq_true,Bool.and_eq_true] at k
  exact k.elim And.left (fun s => s.1.1.1)

theorem no_change (u : i ∈ Gate.rows (steer X₀)) (a : turn X₀ i ≠ true) :
    Gate.incoming (steer X₀) i = Gate.incoming X₀.1.1.1 i ∧
      Gate.ink (steer X₀) i = Gate.ink X₀.1.1.1 i ∧
      record X₀ i = X₀.1.1.2 i := by
  rw [Gate.incoming,Gate.ink,route_in u,ite_eq_right a,record,
    tab_in _ _ (in_steer.mp u).1,cardAt]
  simp [a,Gate.ink,Gate.incoming]

theorem changed (u : i ∈ Gate.rows (steer X₀)) (a : turn X₀ i = true) :
    Gate.incoming (steer X₀) i = headAt X₀ i ∧
      Gate.ink (steer X₀) i = X₀.1.2.2.2 (headAt X₀ i) ∧
      inkAt (record X₀) i = Ledger.leaf F (pin X₀ i) (headAt X₀ i) := by
  rw [Gate.incoming,Gate.ink,route_in u,ite_eq_left a,inkAt,record,
    tab_in _ _ (in_steer.mp u).1,cardAt]
  simp [a,changeAt,leaf_eq]

theorem preserved_gate (u : i ∈ Gate.rows (steer X₀)) (v : j ∈ Gate.rows (steer X₀))
    (k : X₀.2.1.2.1 < X₀.2.1.2.2) :
    Gate.gate (steer X₀) j i = Gate.gate X₀.1.1.1 j i := by
  obtain ⟨h,_,b⟩ := Gate.existsAt_iff.mp (old_in u)
  obtain ⟨q,a,_⟩ := Gate.existsAt_iff.mp (old_in v)
  obtain ⟨_,_,_,s,y⟩ := route_names u
  have w := (route_names v).2.2.2.1
  rw [Bool.eq_iff_iff,Gate.gate_iff,Gate.gate_iff,Gate.col,Gate.col,route_sources,
    Gate.existsAt_iff,Gate.existsAt_iff,s,y,w]
  simp only [u,v,h,q,true_and,a.trans_lt b,a.trans_lt k]

end NR15.Root.Display
