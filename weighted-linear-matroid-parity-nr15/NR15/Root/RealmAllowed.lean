import NR15.Root.RealmGreatest

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I J : Type} [Field F] [DecidableEq F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ} {i j : J} {k : I} {X : Finset J} {Z U W : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}
  {K B : Matrix (Axis I Y) (Axis I Y) F} {χ : Axis I Y → Bool}
  {S T Q D E G : Finset (Axis I Y)} {x y z : Axis I Y} {h p : Axis I Y → Axis I Y}
  {e : ℕ → Hall.Role (Axis I Y) F} {R V H P : Finset ℕ} {j₀ : ℕ}
variable (w : Claim K rank o a S D h W R V e i x P)
include w
variable (d : Delivered K rank o a S W V e i x P b Z)
include d



theorem Claim.allowed (v : Slots.Weak rank b c) (u : U ⊆ W)
    (q : Nonsingular K (next o a c U)) :
    extra I o b c ⊆ activeSet rank o b S := by
  have y := w.foremost d v u q
  have s := w.span _ (d.rise.trans v) _ u q
  intro l m
  obtain ⟨j,n,e₀⟩ := mem_extra.mp m
  have t := (v j).resolve_left n.symm
  have g : a j ≠ c j := by
    intro z
    rcases d.rise j with p|p
    · exact n (p.trans z)
    exact (p.trans t).ne (congrArg _ z)
  have r := s (extra_tip g)
  have z : tip I c j ∈ S := (mem_union.mp r).resolve_right fun e =>
    n (by obtain rfl := (w.iff_tip r).mp e; exact y.symm)
  have p : tip I c j ∈ activeSet rank o b S := active_tip.mpr ⟨z,t⟩
  rcases e₀ with rfl|rfl
  · exact (active_realm rank o b S).pair p
  exact p

theorem Claim.mass : Hall.mass e (pair (pivot I o a i) x) P = next o a b Z := by
  have r := w.span _ d.rise _ d.available d.accepted
  rw [w.attempt r d.changed,d.charged,d.reserved,← d.selected,Hall.mass]
  exact w.file.union_eq w.best.sub w.ok.picked



end NR15.Root.Board
