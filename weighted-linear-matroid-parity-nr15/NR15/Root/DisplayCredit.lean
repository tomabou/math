import NR15.Root.DisplayFuture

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

variable {Y Y' : Cards F} {τ : Gate.Tape} {ends : Bool → I} {mask : Mem Bool}

variable {B' : Gate.Board} {Y₀ : Cards F} {z₀ : Notes F}

structure Credit (z z' : Notes F) (m : ℕ) : Prop where
  held : ∀ a y, Held z.1.2 z.1.1 a y → Held z'.1.2 z'.1.1 a y
  spare : ∀ i < m, Spare z.1.2 z.1.1 i → Spare z'.1.2 z'.1.1 i

theorem Credit.refl : Credit z z m :=
  ⟨fun _ _ x => x,fun _ _ x => x⟩

theorem Credit.trans (u : Credit z z' m) (v : Credit z' z₀ n) (b : m ≤ n) :
    Credit z z₀ m :=
  ⟨fun _ _ h => v.held _ _ (u.held _ _ h),
    fun _ d h => v.spare _ (d.trans_le b) (u.spare _ d h)⟩

theorem Credit.append (s : Stack) :
    Credit z (Carrier.append m t s z a A) a := by
  refine ⟨fun _ _ p => kept p,?_⟩
  intro i d h b y q
  obtain ⟨j,u,v⟩ := q
  change j < z.1.1+1 at u
  change store z.1.2 z.1.1 (a,A) j = _ at v
  rcases (Nat.lt_succ_iff.mp u).eq_or_lt with rfl|l
  · rw [store_same] at v
    exact .inl (d.trans_eq (Prod.mk.inj v).1)
  exact h _ _ ⟨_,l,(store_other _ _ l.ne).symm.trans v⟩

theorem Snapshot.credit (v : Snapshot ι χ m z e H V r B Y l t)
    (u : Credit z z' (m+l)) : Snapshot ι χ m z' e H V r B Y l t := by
  refine { v with panel := v.panel.register u.held ?_ }
  intro i d h
  exact u.spare _ (Nat.add_lt_add_left (v.size _ (lift d)) _)
    (v.panel.echo _ (v.panel.transit _ d h) h).2.2

end NR15.Root.Display
