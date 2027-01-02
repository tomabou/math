import NR15.Canopy.First

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Canopy

open NR53 NR53.Phys NR53.Front NR53.Phys.Roll NR53.Phys.Reader.Collect
open NR53.Branched NR53.Wedge NR53.Repair.Actual Old
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m k l t r s b : ℕ}
  {z : Layer F} {f g y : Replace.Packet F}
  {i j : Fin n} {x : Fin m} {L : ℕ → Set (Fin n)} {J : ℕ → Set (Fin m)}
  {e : Fin m ↪ Fin n} {U V : Set (Fin n)}
open NR53.Phys.Reader
open NR53.Phys.Reader.Collect


def Section (L : ℕ → Set (Fin n)) (k l : ℕ) (U : Set (Fin n)) :=
  (∀ i, k ≤ i → i < l → L i ⊆ U) ∧ Seq L k l

theorem together (_d : k ≤ t)
    (a : Section L k t (L t)) (b : Section L (t+1) l (V \ L t))
    (h : L t ⊆ V) (q : ∃ i ∈ L t, ∀ j ∈ V \ L t, j < i) :
    Section L k l V := by
  have left (r) (u : k ≤ r) (v : r ≤ t) : L r ⊆ L t := by
    rcases v.eq_or_lt with rfl|v
    · exact Set.Subset.rfl
    exact a.1 _ u v
  constructor
  · intro r u v
    rcases le_or_gt r t with s|s
    · exact (left r u s).trans h
    exact (b.1 _ s v).trans Set.diff_subset
  intro r s u v w
  rcases lt_trichotomy s t with st|rfl|st
  · exact a.2 r s u v st
  · exact Or.inl (left _ u v.le)
  rcases le_or_gt r t with rt|rt
  · have g := b.1 _ st w
    obtain ⟨i,hi,ri⟩ := q
    exact .inr ⟨_,rt,st,left _ u rt,Set.disjoint_left.mpr (fun _ a b => (g b).2 a),
      i,hi,fun _ v => ri _ (g v)⟩
  exact b.2 _ _ rt v w

def Progress (n : ℕ) (z : Layer F) (f g : Replace.Packet F) :=
  Collect.Prefix f g ∧ ∀ y, Collect.Prefix g y →
    Section (Old.area n y) f.1 g.1 (live n z)

theorem Progress.skip (n : ℕ) (z : Layer F) (f : Replace.Packet F) :
    Progress n z f f :=
  ⟨.refl _,fun _ _ => ⟨fun _ a b => by omega,fun _ _ a b c => by omega⟩⟩

theorem Progress.go (w : z.1.1.1 = n) (v : pending z = true)
    (a : Progress n (kids z) f g) (b : Progress n (tail z) (push z g) y) :
    Progress n z f y := by
  refine ⟨a.1.trans ((Collect.Prefix.append _ _).trans b.1),?_⟩
  intro x p
  have r := b.1.trans p
  have h : Old.area n x g.1 = group n z := by
    have q : x.2.1.2 g.1 = (line z (pivot z)).1 :=
      (r.flags g.1 (Nat.lt_succ_self _)).trans (store_same _ _ _)
    ext i
    change (x.2.1.2 g.1).2.2.2.2 i.val = true ↔ _
    rw [q]
    rfl
  have i₀ := a.2 x ((Collect.Prefix.append _ _).trans r)
  have i₁ := b.2 x p
  refine together (t:=g.1) a.1.len ?_ ?_ ?_ ?_
  · exact ⟨fun _ k l => ((i₀.1 _ k l).trans (opening w).1).trans h.ge,i₀.2⟩
  · exact ⟨fun _ k l => ((i₁.1 _ k l).trans (opening w).2).trans (by rw [h]),i₁.2⟩
  · rw [h]; exact fun _ m => ((group_iff w).mp m).1
  rw [h]
  exact priority w v


end NR15.Canopy
