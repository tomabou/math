import NR15.Root.RealmChoice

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

theorem extra_tip (m : a i ≠ b i) : tip I b i ∈ extra I o a b :=
  mem_extra.mpr ⟨i,m,.inr rfl⟩

theorem extra_pivot (m : a i ≠ b i) : pivot I o a i ∈ extra I o a b :=
  mem_extra.mpr ⟨i,m,.inl rfl⟩

variable (w : Realm rank o a S h)
include w

theorem Realm.choice (s : extra I o a b ⊆ S) : Path.Choice h id (extra I o a b) := by
  intro x m
  obtain ⟨i,n,r⟩ := mem_extra.mp m
  have y := (w.atTip (s (extra_tip n))).1
  have t : h x = pivot I o a i := by
    rcases r with rfl|rfl
    · exact (w.atPivot (s m)).1
    exact y
  rw [t]
  refine ⟨_,y,tip_pivot,?_⟩
  intro z l
  refine ⟨fun p => ?_,fun p => mem_extra.mpr ⟨i,n,p⟩⟩
  obtain ⟨j,d,q⟩ := mem_extra.mp p
  have c : h z = pivot I o a j := by
    rcases q with rfl|rfl
    · exact (w.atPivot (s p)).1
    exact (w.atTip (s p)).1
  obtain rfl := pivot_eq.mp (c.symm.trans l)
  exact q

theorem Realm.weak (s : extra I o a b ⊆ S) (t : extra I o a c ⊆ S)
    (u : Slots.Weak rank b c) :
    Weak h (priority I rank) (extra I o a b) (extra I o a c) := by
  intro x m
  obtain ⟨i,n,r⟩ := mem_extra.mp m
  rcases u i with d|d
  · exact .inl (mem_extra.mpr ⟨i,by rwa [d],
      r.imp_right (fun z => z.trans (tip_eq.mpr ⟨rfl,d.symm⟩))⟩)
  have q : a i ≠ c i := fun r =>
    ((w.atTip (s (extra_tip n))).2.trans d).ne (congrArg _ r)
  rcases r with rfl|rfl
  · exact .inl (extra_pivot q)
  exact .inr ⟨_,extra_tip q,((w.atTip (t (extra_tip q))).1).trans (w.atTip (s m)).1.symm,d⟩

theorem Realm.yard (a₀ : Alt K) (p : NoCycle K rank o a) : Yard K h S := by
  refine ⟨a₀,w.idem,w.all,fun _ m => w.sorts m,?_⟩
  intro Q g v
  obtain ⟨b,u,rfl⟩ := w.assignChoice g.1 g.2.1
  obtain rfl := p _ u v
  obtain ⟨x,m⟩ := g.2.2
  simp at m

end NR15.Root.Board
