import NR15.Root.RealmStill

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ} {i j : J} {k : I} {X : Finset J} {Z U W : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}
  {K B : Matrix (Axis I Y) (Axis I Y) F} {χ : Axis I Y → Bool}
  {S T Q D E G : Finset (Axis I Y)} {x y z : Axis I Y} {h p : Axis I Y → Axis I Y}

variable (w : Realm rank o a S h)
include w

theorem Realm.later (g : Slots.First rank o) (r : Slots.Weak rank a b)
    (m : x ∈ extra I o a b ∩ S) (n : x ≠ h x)
    (t : y ∈ S) (v : h y = h x) (u : y ≠ h y) :
    (y ∈ activeSet rank o b S ∧ y ≠ activeOwner rank o b S y ↔
      priority I rank x < priority I rank y) ∧
    (priority I rank x < priority I rank y → activeOwner rank o b S y = convert I Y x) := by
  obtain ⟨q,p⟩ := mem_inter.mp m
  obtain ⟨i,rfl,z,e⟩ := w.ceiling p n q
  obtain ⟨j,c,rfl⟩ := w.left t u
  rw [(w.atTip t).1,e,pivot_eq] at v
  subst j
  rw [priority_tip,priority_tip]
  have a₀ := active_realm rank o b S
  constructor
  · refine ⟨fun p => (active_tip.mp p.1).2,fun d => ?_⟩
    have m := (active_tip (o:=o)).mpr ⟨t,d⟩
    exact ⟨m,by rw [(a₀.atTip m).1]; exact tip_pivot⟩
  intro d
  exact (a₀.atTip (active_tip.mpr ⟨t,d⟩)).1.trans
    (pivot_swapped (fun f => g.keep r i (fun a => z (a.symm.trans f)) f))

theorem Realm.morph [DecidableEq F] (g : Slots.First rank o) (r : Slots.Weak rank a b)
    (y : Yard (remaining M o a U) h S)
    (q : Path.Choice h id (extra I o a b ∩ S))
    (w₀ : Alt B) (v : NoCycle B rank o b) :
    Hall.Morph (remaining M o a U) B h (activeOwner rank o b S) (priority I rank)
      (convert I Y) S (extra I o a b ∩ S) (activeSet rank o b S) := by
  have t := active_realm rank o b S
  refine ⟨y,t.yard w₀ v,t.ranked,inter_subset_right,q,fun _ => w.next_out,fun _ => w.still,
    ?_,fun _ m n _ => w.later g r m n⟩
  intro x m a
  obtain ⟨p,u⟩ := mem_inter.mp m
  obtain ⟨i,rfl,d,_⟩ := w.ceiling u a p
  exact ⟨Hollow.free_socket (socket M b i) (by simp [used,d.symm]),w.fork d⟩

end NR15.Root.Board
