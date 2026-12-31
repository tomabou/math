import NR53.RestartSorted

/-! The four masks select exactly the image of the desired names. Compute one original representative per endpoint before translating the addresses. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restart
open Finset Matrix Skew Ordinary Phys
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m r p h : ℕ} {S T : Selection r} {a : Layout p S n}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p} {L : Prices r h}
  {τ : Reprice.Task (Name p S) m} {e : Fin m ↪ Fin n}
  {f : Name p S × Bool ↪ Fin n} {i j : Fin n}
  {v : Addr} {s : Mem Bool} {l : Answer}
variable {z : Labels}

section

namespace Locates
variable (u : Locates z a f)
include u

theorem union (i : Fin n) : z.includeAt i.val = true ↔ i ∈ Set.range f := by
  rw [Labels.includeAt,Labels.unionAt,tab_in _ _ (i.isLt.trans_eq u.size.symm)]
  simp only [Bool.or_eq_true,u.first i,u.second i,u.solo i,u.last i]
  constructor
  · rintro (((⟨j,g⟩|⟨j,g⟩)|⟨j,g⟩)|⟨j,g⟩) <;> exact ⟨_,g.symm⟩
  rintro ⟨⟨j|j,b⟩,rfl⟩ <;> cases b
  · exact .inl (.inl (.inl ⟨_,rfl⟩))
  · exact .inl (.inl (.inr ⟨_,rfl⟩))
  · exact .inl (.inr ⟨_,rfl⟩)
  · exact .inr ⟨_,rfl⟩

theorem owner (h : Name p S) (b : Bool) :
    z.old (f (h,b)).val = (f (h,true)).val := by
  cases h with
  | inl j =>
    cases b
    · rw [Labels.old,ite_eq_left ((u.first _).mpr ⟨j,rfl⟩),u.label,u.label,← u.loc.tip,u.loc.other]
    simp [Labels.old,u.first,u.solo,f.injective.eq_iff]
  | inr j =>
    cases b
    · rw [Labels.old,ite_eq_right (by simp [u.first,f.injective.eq_iff]),
        ite_eq_left ((u.solo _).mpr ⟨j,rfl⟩),u.unit,u.dummy]
    simp [Labels.old,u.first,u.solo,f.injective.eq_iff]

theorem inside (s : Mem Bool) :
    ∃ e : Fin (z.width s) ↪ Fin n, Assign (z.ids s) e (fun i => s i.val) ∧
      Set.range e = Set.range f := by
  have c : ∃ e : Fin (sort z.includeAt s z.size).1.1 ↪ Fin n,
      Assign (sort z.includeAt s z.size) e (fun i => s i.val) ∧
      ∀ i : Fin n, i ∈ Set.range e ↔ z.includeAt i.val = true := by
    rw [u.size]
    exact sorted _ _ _
  obtain ⟨e,h,y⟩ := c
  exact ⟨e,h,Set.ext (fun i => (y i).trans (u.union i))⟩

end Locates

theorem renamed (w : Fin p → ℤ) (J : Selection p) (g : Set.range e = Set.range f) :
    ∃ τ : Reprice.Task (Name p S) m, (∀ i, e (τ.place i) = f i) ∧
      ∀ i, τ.toll (.inl i) = pairFee J w i := by
  have a (i) : f i ∈ Set.range e := by rw [g];exact ⟨i,rfl⟩
  choose k h using a
  have b : Function.Bijective k := by
    constructor
    · intro i j u
      exact f.injective (by rw [← h i,← h j,u])
    intro j
    have t : e j ∈ Set.range f := by rw [← g];exact ⟨j,rfl⟩
    obtain ⟨i,v⟩ := t
    exact ⟨i,e.injective ((h i).trans v)⟩
  refine ⟨⟨Equiv.ofBijective k b,Sum.elim (pairFee J w) (fun _ => 0),?_,fun _ => True⟩,h,fun _ => rfl⟩
  rintro (i|i)
  · change pairFee J w i % 2 = 0
    rw [pairFee];split <;> omega
  · rfl

end

/-! Verification of the new address arrays, the postorder pivot names and the gate indicator at every compacted coordinate. -/
section

namespace Locates
variable (u : Locates z a f)
include u

variable (y : Assign (z.ids s) e (fun i => s i.val)) (g : ∀ i, e (τ.place i) = f i)

include g in
theorem maps : Maps τ a e :=
  ⟨fun _ => (g _).trans (u.label _ _),fun _ => (g _).trans (u.unit _)⟩

include y g

theorem heads (i : Fin m) :
    (z.output s).2.1 i.val = (Recording.label τ i).val := by
  have h : i.val < z.width s := i.isLt.trans_eq y.size.symm
  have k : z.lookup s i.val = (e i).val := y.label _
  change tab 0 (z.width s) (fun i => z.rename s (z.old (z.lookup s i))) i.val = _
  rw [tab_in _ _ h,k]
  obtain ⟨⟨a,b⟩,rfl⟩ := τ.place.surjective i
  rw [g,u.owner,← g]
  change z.rename s _ = (τ.snd (τ.name _)).val
  rw [show τ.name (τ.place (a,b)) = a by simp [Reprice.Task.name]]
  exact y.pos _

theorem names : Names (layout τ) (z.output s) := by
  have d := u.maps g
  have t (i : Fin p) : (z.output s).1 i.val = ((layout τ).leg (i,false)).val := by
    change tab 0 z.pairs (fun i => z.rename s (z.loc.1 i)) i.val = _
    rw [u.pairs,tab_in _ _ i.isLt,u.loc.tip,← d.pair]
    exact y.pos _
  refine ⟨t,?_,?_⟩
  · intro i
    rw [t,u.heads y g]
    change (Recording.label τ (τ.fst (.inl i))).val = (τ.snd (.inl i)).val
    simp [Recording.label]
  · intro j
    change tab 0 z.rows (fun i => z.rename s (z.loc.2.2 i)) j.val.val = _
    rw [u.rows,tab_in _ _ j.val.isLt,u.loc.one,← d.unit]
    exact y.pos _

theorem mark : Marks τ (z.signal F s) := by
  intro i
  have h : i.val < z.width s := i.isLt.trans_eq y.size.symm
  have k : z.lookup s i.val = (e i).val := y.label _
  have r : z.tags.2.2.2 (e i).val = true ↔ dummyRow τ i := by
    rw [u.last]
    exact exists_congr fun j => by rw [← g,e.injective.eq_iff]; rfl
  rw [Labels.signal,tab_in _ _ h,k]
  exact if_congr r rfl rfl

end Locates

abbrev Request (F : Type) := Labels × Tableau F × Replace.Packet F

def copy (d : Request F) : Copy F :=
  let s := d.2.1.1.2.1
  ((d.1.ids s,d.2),d.1.output s,d.1.signal F s)

theorem Locates.place {d : Request F} (u : Locates d.1 a f)
    (lit : ∀ j, d.2.1.1.2.1 (a.unit j).val = true)
    (gray : ∃ b, ∀ j : ↥S, d.2.1.1.2.1 (f (.inr j,true)).val = b)
    (w : Fin p → ℤ) (J : Selection p) :
    ∃ (m : ℕ) (τ : Reprice.Task (Name p S) m) (e : Fin m ↪ Fin n),
      Placed τ a e (copy d).1 (copy d).2.1 (copy d).2.2 ∧
      ∀ i, τ.toll (.inl i) = pairFee J w i := by
  obtain ⟨e,b,r⟩ := u.inside d.2.1.1.2.1
  obtain ⟨τ,g,y⟩ := renamed w J r
  refine ⟨_,τ,e,⟨u.maps g,b,u.names b g,u.mark b g,u.heads b g,?_,?_⟩,y⟩
  · intro j
    apply (b.row _).mpr
    have z : e (Units τ j) = a.unit j := (u.maps g).unit j
    simp only [z,lit]
  · obtain ⟨t,c⟩ := gray
    refine ⟨t,fun j => ?_⟩
    apply Bool.eq_iff_iff.mpr
    refine decide_eq_true_iff.trans ((b.row _).trans ?_)
    have z : e (gate τ j) = f (.inr j,true) := g _
    simp only [z,c]

end

end NR53.Branched.Restart
