import NR15.Root.RealmActive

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

theorem Realm.fork (n : a i ≠ b i) : plug I b i ∉ S := by
  intro m
  obtain ⟨j,c,_,_,_,e⟩ := w.form _ m
  rcases e with e|e
  · rw [pivot] at e
    split at e
    · contradiction
    exact n (plug_eq.mp e).2.symm
  contradiction

theorem Realm.ceiling (m : x ∈ S) (u : x ≠ h x) (p : x ∈ extra I o a b) :
    ∃ i, x = tip I b i ∧ a i ≠ b i ∧ h x = pivot I o a i := by
  obtain ⟨j,c,rfl⟩ := w.left m u
  obtain ⟨i,t,d⟩ := mem_extra.mp p
  have y := d.resolve_left tip_pivot
  exact ⟨i,y,t,y.symm ▸ (w.atTip (y ▸ m)).1⟩

theorem Realm.new_off (g : Slots.First rank o) (r : Slots.Weak rank a b) (s : x ∈ activeSet rank o b S) :
    x ∉ used o a U ∪ next o a b Z := by
  have p := active_realm rank o b S
  obtain ⟨i,c,t,m,_,z⟩ := p.form _ s
  have n := w.fresh (active_tip.mp m).1
  have d : b i ≠ c i := fun z => t.ne (congrArg _ z)
  rcases z with rfl|rfl
  · rw [pivot]
    split
    next y =>
      have e : o i = a i := by_contra fun n => g.keep r _ n y
      simp only [mem_union,used,next_hub]
      grind
    simp only [mem_union,used,next_plug]
    grind
  simp [used,n.symm,d.symm]

theorem Realm.next_out (m : x ∈ activeSet rank o b S) (u : x ≠ activeOwner rank o b S x) :
    x ∈ S ∧ x ≠ h x := by
  obtain ⟨i,c,rfl⟩ := (active_realm rank o b S).left m u
  have p := (active_tip.mp m).1
  exact ⟨p,by rw [(w.atTip p).1]; exact tip_pivot⟩

theorem Realm.still (m : x ∈ S) (n : h x ∉ extra I o a b ∩ S) :
    x ∈ activeSet rank o b S ∧ activeOwner rank o b S x = h x := by
  obtain ⟨i,c,d,v,t,q⟩ := w.form _ m
  have e : a i = b i := by_contra fun f =>
    n (mem_inter.mpr ⟨t.symm ▸ extra_pivot f,w.hub m⟩)
  have z : tip I c i ∈ activeSet rank o b S := active_tip.mpr ⟨v,by rwa [← e]⟩
  have y := active_realm rank o b S
  have l := pivot_equal (o:=o) (I:=I) e
  rw [t]
  rcases q with rfl|rfl
  · rw [l]
    exact ⟨y.pair z,(y.atPivot (y.pair z)).1⟩
  exact ⟨z,(y.atTip z).1.trans l.symm⟩

end NR15.Root.Board
