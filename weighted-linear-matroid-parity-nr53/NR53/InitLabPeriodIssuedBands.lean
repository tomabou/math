import NR53.InitLabPeriodTier
import NR53.RibbonRoot

/-! Positive child records carry the links needed by the support list. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Phys Bands Finset Matrix Module Skew Skew.Hubs Front Wedge Wedge.Spin Wedge.Spin.Fold Classical Packing
variable {F : Type} [Field F] {n : ℕ} {γ : Fin n → Bool} {μ : Fin n → ℕ}
  {p s : Fin n → ℤ} {h h' : Fin n → Pile F} {i j k : Fin n} {L G : Set (Fin n)}
  {d : Plate F n} {P : FamilyOut F (Fin n)} {a : Fin n → Fin n}
variable {xs ys zs : List (Bands.Stamp n)} {b c v : Bands.Stamp n}
open Phys.Reader
variable {S : Set (Fin n)}

theorem Tier.at_child (g : Tier μ γ h L j) (u : d.Points h L)
    (m : d.Inside s j L P) (t : k ∈ centers d.pin L) :
    Tier μ γ d.old (part d.pin k) k ∧
    (μ k < (d.old k).2.1 → IndexStack.wide k (part d.pin k) → agree γ L (part d.pin k) → linked γ k j) := by
  rw [← branch_eq u m t]
  constructor
  · have p : (childAt h L k).Nonempty := by rw [branch_eq u m t];exact ⟨k,t.2⟩
    apply (g.down p u.exists_at).change
    intro i v
    have x := u.from_old _ v.1
    exact .inr ⟨x.len.symm,x.height.symm,fun _ b => (x.cells _ (by rwa [x.height])).symm⟩
  cases g with
  | flat y _ e => exact ((u.exists_at j y).ne (e _ y).symm).elim
  | more _ _ _ _ _ f => exact fun z => f k (by rw [branch_eq u m t];exact t.2) (z.trans_eq (u.from_old _ t.1).height)

structure IssuedBands (h : Fin n → Pile F) (γ : Fin n → Bool) (a : Fin n → Fin n) (S : Set (Fin n))
    (xs : List (Bands.Stamp n)) : Prop where
  list : Ribbon γ (a ⁻¹' S) xs
  under : ∀ b ∈ xs, ∃ j ∈ S, 0 < (h j).2.1 ∧ below γ b (part a j) j

theorem IssuedBands.root (g : IssuedBands d.old γ d.pin (centers d.pin L) xs) (r : Tier 0 γ h L j)
    (u : d.Points h L) (m : d.Inside s j L P) :
    Ribbon γ L ((L,j)::xs) ∧ ∀ b ∈ (L,j)::xs, below γ b L j := by
  have w : ∀ b ∈ xs, below γ b L j := by
    intro b v
    obtain ⟨k,t,pos,l⟩ := g.under _ v
    exact l.trans (m.subset _ t) ((r.at_child u m t).2 pos) (g.list.inside v).1
  have y := g.list
  rw [cells m] at y
  refine ⟨.root y r.here r.thin.small w,?_⟩
  intro b t
  rcases List.mem_cons.mp t with rfl|t
  · exact ⟨Set.Subset.rfl,fun _ _ => .inl rfl⟩
  exact w b t

theorem IssuedBands.merge (pos : 0 < (h j).2.1) (v : j ∈ S)
    (g : Ribbon γ (part a j) xs) (b : ∀ c ∈ xs, below γ c (part a j) j)
    (r : IssuedBands h γ a (S \ {j}) ys) : IssuedBands h γ a S (ys ++ xs) := by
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
  exact ⟨j,v,pos,b _ t⟩

end NR53.Branched.Rescan.Period
