import NR53.PeelLicense
import NR53.BandsRows

/-! A postorder trace retains the real support, pivot and the inheritance rule for every ancestor. Reverse postorder permits a direct induction on appended roots. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Bands
open Finset Matrix Module Skew Skew.Hubs Front Wedge Wedge.Spin Wedge.Spin.Fold Classical Packing
variable {F : Type} [Field F] {n : ℕ} {γ : Fin n → Bool}
  {p s : Fin n → ℤ} {h h' : Fin n → Pile F} {i j k : Fin n} {L G : Set (Fin n)}
  {d : Plate F n} {P : FamilyOut F (Fin n)} {a : Fin n → Fin n}

section

abbrev Stamp (n : ℕ) := Set (Fin n) × Fin n

def below (γ : Fin n → Bool) (b : Stamp n) (L : Set (Fin n)) (j : Fin n) :=
  b.1 ⊆ L ∧ (IndexStack.wide b.2 b.1 → agree γ L b.1 → linked γ b.2 j)

inductive Ribbon (γ : Fin n → Bool) : Set (Fin n) → List (Stamp n) → Prop
  | nil {L : Set (Fin n)} : Ribbon γ L []
  | merge {L G : Set (Fin n)} {xs ys : List (Stamp n)}
      (l : Ribbon γ L xs) (r : Ribbon γ G ys) (d : Disjoint L G) :
      Ribbon γ (L ∪ G) (ys ++ xs)
  | root {L : Set (Fin n)} {j : Fin n} {xs : List (Stamp n)}
      (l : Ribbon γ L xs) (p : j ∈ L) (s : binary γ L)
      (v : ∀ b ∈ xs, below γ b L j) : Ribbon γ L ((L,j)::xs)

variable {xs ys zs : List (Stamp n)} {b c v : Stamp n}

theorem Ribbon.sub (u : Ribbon γ L xs) (d : ys.Sublist xs) : Ribbon γ L ys := by
  induction u generalizing ys with
  | nil =>
    have t : ys = [] := by simpa using d
    exact t.symm ▸ .nil
  | merge _ _ e l r =>
    obtain ⟨w,q,rfl,h,k⟩ := List.sublist_append_iff.mp d
    exact .merge (l k) (r h) e
  | root _ p s v ih =>
    rcases List.sublist_cons_iff.mp d with h|⟨w,rfl,h⟩
    · exact ih h
    exact .root (ih h) p s (fun b m => v b (h.subset m))

theorem Ribbon.inside (u : Ribbon γ L xs) (e : b ∈ xs) :
    b.2 ∈ b.1 ∧ binary γ b.1 ∧ b.1 ⊆ L := by
  induction u with
  | nil => simp at e
  | merge _ _ _ l r =>
    rcases List.mem_append.mp e with m|m
    · exact ⟨(r m).1,(r m).2.1,Set.Subset.trans (r m).2.2 Set.subset_union_right⟩
    exact ⟨(l m).1,(l m).2.1,Set.Subset.trans (l m).2.2 Set.subset_union_left⟩
  | root _ p s _ ih =>
    rcases List.mem_cons.mp e with rfl|m
    · exact ⟨p,s,Set.Subset.rfl⟩
    exact ih m

theorem below.trans (u : below γ b G k) (e : G ⊆ L)
    (t : IndexStack.wide k G → agree γ L G → linked γ k j)
    (m : b.2 ∈ b.1) : below γ b L j := by
  refine ⟨u.1.trans e,fun v a => ?_⟩
  exact (u.2 v (fun i w => a i (e w))).trans
    (t (lift_wide v m u.1 k) (fun i w h => u.1 (a i w h)))

end

/-! Translate the pivot inheritance law through a single saved plate. Its children have the same support and the same stack entries as the logical children. -/
section
variable {xs ys zs : List (Stamp n)} {b c v : Stamp n}
open Reader
variable {S : Set (Fin n)}

theorem branch_eq (u : d.Points h L) (m : d.Inside s j L P) (t : k ∈ centers d.pin L) :
    childAt h L k = part d.pin k := by
  ext i
  constructor
  · intro v
    exact Fin.ext ((u.head i v.1).symm.trans v.2)
  intro r
  have w := m.subset k t r
  exact ⟨w,(u.head i w).trans (congrArg Fin.val r)⟩

theorem Tree.at_child (g : Tree γ h L j) (u : d.Points h L)
    (m : d.Inside s j L P) (t : k ∈ centers d.pin L) :
    Tree γ d.old (part d.pin k) k ∧
    (IndexStack.wide k (part d.pin k) → agree γ L (part d.pin k) → linked γ k j) := by
  rw [← branch_eq u m t]
  constructor
  · have p : (childAt h L k).Nonempty := by rw [branch_eq u m t];exact ⟨k,t.2⟩
    apply (g.down p u.exists_at).change
    intro i v
    have x := u.from_old _ v.1
    exact .inr ⟨x.len.symm,x.height.symm,fun _ b => (x.cells _ (by rwa [x.height])).symm⟩
  cases g with
  | flat y _ e => exact ((u.exists_at j y).ne (e _ y).symm).elim
  | more _ _ _ _ _ f => exact f k

structure Bundle (γ : Fin n → Bool) (a : Fin n → Fin n) (S : Set (Fin n))
    (xs : List (Stamp n)) : Prop where
  list : Ribbon γ (a ⁻¹' S) xs
  under : ∀ b ∈ xs, ∃ j ∈ S, below γ b (part a j) j

theorem Bundle.root (g : Bundle γ d.pin (centers d.pin L) xs) (r : Tree γ h L j)
    (u : d.Points h L) (m : d.Inside s j L P) :
    Ribbon γ L ((L,j)::xs) ∧ ∀ b ∈ (L,j)::xs, below γ b L j := by
  have w : ∀ b ∈ xs, below γ b L j := by
    intro b v
    obtain ⟨k,t,l⟩ := g.under _ v
    exact l.trans (m.subset _ t) (r.at_child u m t).2 (g.list.inside v).1
  have y := g.list
  rw [cells m] at y
  refine ⟨.root y r.here r.thin.small w,?_⟩
  intro b t
  rcases List.mem_cons.mp t with rfl|t
  · exact ⟨Set.Subset.rfl,fun _ _ => .inl rfl⟩
  exact w b t

theorem Bundle.merge (v : j ∈ S)
    (g : Ribbon γ (part a j) xs) (b : ∀ c ∈ xs, below γ c (part a j) j)
    (r : Bundle γ a (S \ {j}) ys) : Bundle γ a S (ys ++ xs) := by
  have e : a ⁻¹' S = part a j ∪ a ⁻¹' (S \ {j}) := by
    ext i
    change a i ∈ S ↔ a i = j ∨ a i ∈ S ∧ a i ≠ j
    by_cases t : a i = j <;> simp [t,v]
  constructor
  · rw [e]
    exact .merge g r.list (Set.disjoint_left.mpr (fun _ c m => m.2 c))
  intro y h
  rcases List.mem_append.mp h with t|t
  · obtain ⟨k,s,u⟩ := r.under _ t
    exact ⟨k,s.1,u⟩
  exact ⟨j,v,b _ t⟩

end

end NR53.Phys.Bands
