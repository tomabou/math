import NR15.Root.RealmBasic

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

theorem Realm.each (s : Q ⊆ S) (q : Path.Choice h id Q) (u : x ∈ Q) :
    ∃ i b, tip I b i ∈ Q ∧ pivot I o a i ∈ Q ∧ (x = pivot I o a i ∨ x = tip I b i) := by
  obtain ⟨t,y,m,n,d⟩ := Hall.fresh_arm w.idem q u
  obtain ⟨i,b,rfl⟩ := w.left (s m) n
  have e := (w.atTip (s m)).1
  rw [← d,e] at t
  refine ⟨i,b,m,t,?_⟩
  by_cases z : x = h x
  · exact .inl (z.trans (d.symm.trans e))
  exact .inr (Hall.one_arm q u z m n d.symm)

theorem Realm.unique (s : Q ⊆ S) (q : Path.Choice h id Q) (u : tip I b i ∈ Q)
    (v : tip I c i ∈ Q) : b i = c i := by
  have a := (w.atTip (s u)).1
  have d := (w.atTip (s v)).1
  exact (tip_eq.mp (Hall.one_arm q u (by rw [a]; exact tip_pivot)
    v (by rw [d]; exact tip_pivot) (a.trans d.symm))).2

theorem Realm.assignChoice (s : Q ⊆ S) (q : Path.Choice h id Q) :
    ∃ b, Slots.Weak rank a b ∧ extra I o a b = Q := by
  classical
  have d : ∀ i, ∃ y : Y i, (y = a i ∨ rank i (a i) < rank i y) ∧
      ∀ b, tip I b i ∈ Q ↔ a i ≠ y ∧ b i = y := by
    intro i
    by_cases z : ∃ b, tip I b i ∈ Q
    · obtain ⟨b,m⟩ := z
      refine ⟨b i,.inr (w.atTip (s m)).2,fun c =>
        ⟨fun u => ⟨w.fresh (s m),w.unique s q u m⟩,fun r =>
          ((tip_eq (i:=i) (j:=i) (I:=I) (a:=b) (b:=c)).mpr ⟨rfl,r.2.symm⟩) ▸ m⟩⟩
    exact ⟨a i,.inl rfl,fun c => iff_of_false (fun u => z ⟨c,u⟩) (fun u => u.1 rfl)⟩
  choose b u r using d
  refine ⟨b,u,Subset.antisymm ?_ ?_⟩
  · intro x m
    obtain ⟨i,n,z⟩ := mem_extra.mp m
    have t := (r _ b).mpr ⟨n,rfl⟩
    rcases z with rfl|rfl
    · rw [← (w.atTip (s t)).1]
      exact (Hall.fresh_arm w.idem q t).1
    exact t
  intro x m
  obtain ⟨i,c,p,_,y⟩ := w.each s q m
  obtain ⟨n,k⟩ := (r i c).mp p
  exact mem_extra.mpr ⟨_,n,y.imp_right (fun z => z.trans (tip_eq.mpr ⟨rfl,k⟩))⟩

end NR15.Root.Board
