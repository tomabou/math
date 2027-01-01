import FastLDMI.TS2.Direct.Basis

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Direct

open Genuine
variable {V U G W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    [Fintype G] [DecidableEq G] {g : V → G} {h : Heads g} {k : V}
    {T : Table V K} {R : Table.Tables g K} {d : Finset V} {r f : V → K}
    {s : Shelf h K} {u : Record V K} {l : ℤ} {B : Matrix V V K}
    {p : ∀ i, s.Label i} {C : Change V K} {a : Arms.Allowed g}
    {pass : (∀ i, Ports h K i) → Prop}

theorem lift (o : Open s R) (c : Context (tests h K) pass)
    {v : ∀ i, Ports h K i} (m : pass v) :
    ∃ j : ∀ i, s.Label i, pass (s.flags.virtual j) := by
  obtain ⟨j,b,_⟩ := c.convert (J:=s.Label) m (fun i => (s.flags i).arm)
    (fun _ _ => True) (by
      intro i r t
      have n : r ≠ 0 := fun h => t (by rw [h,zero_dotProduct])
      obtain ⟨j,q⟩ := detect (s.valid i) (o i).2 n
      exact ⟨j,trivial,q⟩)
  exact ⟨j,b⟩

theorem realize (h : Heads g) (s : Shelf h K) (R : Table.Tables g K)
    (b : ∀ i, Genuine.Valid (h i) (R i) (s.item i))
    {pass : (∀ i, Ports h K i) → Prop}
    (c : Context (tests h K) pass) {p : ∀ i, s.Label i} (m : pass (s.flags.virtual p)) :
    ∃ x, pass x ∧ ∀ i, proposal (h i) (R i) (· ⊆ univ)
      ((s.valid i).flag.support (p i)) (x i) := by
  apply c.replace m
  intro i r t
  obtain ⟨x,y,z⟩ := (b i).actual _ (p i).property
  exact ⟨x,y,(z r).mpr t⟩

theorem iff (h : Heads g) (s : Shelf h K) (R : Table.Tables g K)
    (b : ∀ i, Genuine.Valid (h i) (R i) (s.item i))
    (all : ∀ i, (s.item i).indices = univ)
    {pass : (∀ i, Ports h K i) → Prop} (c : Context (tests h K) pass) :
    (∃ p, pass (s.flags.virtual p)) ↔
      ∃ x, pass x ∧ ∀ i, ∃ D, proposal (h i) (R i) (· ⊆ univ) D (x i) := by
  constructor
  · rintro ⟨p,t⟩
    obtain ⟨x,y,d⟩ := realize h s R b c t
    exact ⟨x,y,fun i => ⟨_,d i⟩⟩
  rintro ⟨x,y,_⟩
  exact lift (s:=s) (R:=R) (fun i => ⟨b i,all i⟩) c y

end Direct

end
end FastLDMI.TS2
