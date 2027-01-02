import NR15.Root.DisplayHouse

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

open Ledger
variable {Y Y' : Cards F} {e' : ℕ → Role I F}
  (u₀ : Labels ι χ m e R r B Y)
include u₀

theorem Labels.transfer (a : Preserves B C (plus r R))
    (p : ∀ i ∈ plus r R, Y' i = Y i) : Labels ι χ m e R r C Y' := by
  have t (i) (d : i ∈ R) := p i (more d)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,u₀.tone⟩
  · intro i h; rw [kind,t _ h]; exact u₀.tag i h
  · intro i h; rw [reprAt,t _ h]; exact u₀.link i h
  · intro i h; simp only [kind,key,t _ h,p _ (lift h)]; exact u₀.echo i h
  · intro i h j g; simp only [key,t _ h,t _ g]; exact u₀.group i h j g
  · intro i h; rw [inkAt,t _ h]; exact u₀.ink i h
  · intro i h; rw [blockAt,t _ h]; exact u₀.first i h
  intro i h
  rw [Gate.incoming,Gate.ink,a.names _ (more h)]
  exact u₀.second i h

theorem Labels.cast (p : ∀ i ∈ R, e' i = e i) : Labels ι χ m e' R r B Y := by
  refine ⟨?_,u₀.link,u₀.echo,?_,?_,?_,?_,?_⟩
  · intro i h; rw [p _ h]; exact u₀.tag _ h
  · intro i h j g; rw [p _ h,p _ g]; exact u₀.group _ h _ g
  · intro i h; rw [Hall.chosen,weight,p _ h]; exact u₀.ink _ h
  · intro i h; rw [p _ h]; exact u₀.first _ h
  · intro i h; rw [p _ h]; exact u₀.second _ h
  intro i h; rw [weight,p _ h]; exact u₀.tone _ h

theorem Labels.rename (p : ∀ i ∈ R, g i = r i) : Labels ι χ m e R g B Y :=
  ⟨u₀.tag,fun i h => (u₀.link _ h).trans (p i h).symm,
    fun _ h => by rw [p _ h]; exact u₀.echo _ h,u₀.group,u₀.ink,u₀.first,u₀.second,u₀.tone⟩

variable (v : Panel ι χ m z e R V r B)
include v

theorem Labels.mask : Formal R r (home m B Y).2.1 := by
  unfold home
  dsimp only
  refine ⟨fun i t => ?_,fun i t d => ?_⟩
  · rw [tab_in _ _ (Gate.row.mp (v.active (more t))).1,decide_eq_true (u₀.trims t)]
  rw [tab_in _ _ (Gate.row.mp (v.active (lift t))).1,(u₀.echo i t d).1]
  rfl

theorem Labels.faces (g : Ground W e R V) (s : Vault.Scope ι W m) :
    Physical ι W e R r (home m B Y).2.2 (Gate.extent B) := by
  unfold home
  dsimp only
  have q (i) (t : i ∈ R) := (Gate.row.mp (v.active (lift t))).1
  refine ⟨g.out,q,?_,?_,?_,?_⟩
  all_goals dsimp only
  · intro i t
    rw [tab_in _ _ (q _ t),v.out _ t,decide_eq_true (s _ (g.out _ t))]
  · intro i t; rw [tab_in _ _ (q _ t),v.out _ t]
  · intro i t d
    rw [tab_in _ _ (Gate.row.mp (v.active (more t))).1,(v.proxy i t d).1,
      decide_eq_false (Nat.not_lt.mpr (Nat.le_add_right _ _))]
  intro i t
  rw [tab_in _ _ (Gate.row.mp (v.active (more t))).1,u₀.link _ t]

theorem Labels.patch (u : i ∈ R) :
    Patch ι (Hall.chosen e i) (weight e i) ((home m B Y).1 i) (m-1) := by
  unfold home
  dsimp only
  rw [tab_in _ _ (Gate.row.mp (v.active (more u))).1]
  exact u₀.ink _ u

end NR15.Root.Display
