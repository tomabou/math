import NR15.Flag.LobbyMenu

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Lobby
open NR53 Finset Skew Skew.Hubs Wedge Phys Front
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle Veil Veil.Release
open NR53.Branched NR53.Branched.Refill NR53.Branched.Restart
open NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open Phys.Reader
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {r p n h k : ℕ} {A : Mat F r p}
    {w : Fin p → ℤ} {J K : Selection p} {S S₀ T : Selection r}
    {L : Prices r h} {a : Layout p S n} {e : Reprice.Task (Ordinary.Name p S₀) n}
    {s : S ⊆ S₀} {c d : Upper (Fin n)} {α β : Spin.Structure (Fin n)}
    {f ρ φ : Fin n → Fin n} {π q τ σ η : Fin n → ℤ}
    {Q : FamilyOut F (Fin n)}
    {E A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {δ l l' : ℤ} {j i : Fin n} {P : Set (Fin n)}

theorem simple (s : c.Separate) (h : Labels f ρ c)
    (r : c.full.Pairs (mates a)) (u : c.uniform σ) (t : c.FitsLeaves π σ)
    (b : j ∈ c.zone) (g : f j = j) (w : j ∉ c.hidden) :
    ∃ i ∈ c.zone, i ≠ j ∧ part f j = {j,i} ∧
      mates a j i ∧ σ j = σ i ∧ (π i + π j) % 2 = 0 ∧ i ∉ c.hidden := by
  induction c with
  | real α =>
    obtain ⟨i,q,d,l,m,a,b⟩ := unit_pair (α:=α) h r u t b g
    exact ⟨i,q,d,l,m,a,b,fun v => v⟩
  | cut => exact (w b).elim
  | merge _ _ e y =>
    rcases b with b|b
    · obtain ⟨i,q,d,l,m,a,b,t⟩ := e s.1 h.1 r.1 u.1 t.1 b (fun x => w (.inl x))
      refine ⟨i,.inl q,d,l,m,a,b,fun z => ?_⟩
      rcases z with z|z
      · exact t z
      exact Set.disjoint_left.mp s.2.2 q (Upper.hidden_subset _ z)
    obtain ⟨i,q,d,l,m,a,b,t⟩ := y s.2.1 h.2 r.2 u.2 t.2 b (fun x => w (.inr x))
    refine ⟨i,.inr q,d,l,m,a,b,fun z => ?_⟩
    rcases z with z|z
    · exact Set.disjoint_left.mp s.2.2 (Upper.hidden_subset _ z) q
    exact t z
  | rise _ _ e => exact e s h r u t b w

theorem serves (s : c.Separate) (h : Labels f ρ c)
    (r : c.full.Pairs (mates a)) (u : c.uniform σ) (t : c.FitsLeaves π σ)
    (x : Room c f π q) : Serves (menu a c π q σ) f c.zone := by
  intro j b g
  by_cases y : j ∈ c.hidden
  · obtain ⟨l,α,v,z⟩ := source y
    have k := (named h v z).2
    have w := x l α v _ z
    rw [g] at k w
    exact .inr ⟨_,α,w,k,l,v,rfl⟩
  obtain ⟨i,_,d,p,r,t,m,w⟩ := simple s h r u t b g y
  exact .inl ⟨i,d,p,r,t,m,y,w⟩

theorem site_pairs (e : c.full.Pairs (mates a)) (v : c.Site l α) :
    α.Pairs (mates a) := by
  induction c with
  | real => exact False.elim v
  | cut =>
    obtain ⟨_,rfl⟩ := v
    exact e
  | merge _ _ x y => exact v.elim (x e.1) (y e.2)
  | rise _ _ x => exact x e v

namespace Match
variable (m : Matches (menu a c π q σ) f d)
include m

theorem pairs (v : c.full.Pairs (mates a)) : d.full.Pairs (mates a) := by
  induction m with
  | empty => trivial
  | pair y => exact y.1
  | cut h _ _ =>
    obtain ⟨l,b,_⟩ := h
    have w := site_pairs v b
    exact w
  | merge _ _ a b => exact ⟨a,b⟩
  | rise _ a => exact a

theorem uniform : d.uniform σ := by
  induction m with
  | empty | cut => trivial
  | pair y => exact y.2.1
  | merge _ _ a b => exact ⟨a,b⟩
  | rise _ a => exact a

theorem labels : Labels f f d := by
  induction m with
  | empty => trivial
  | @pair i j h a y =>
    have t := Set.ext_iff.mp y
    exact ⟨a,(t i).mpr (Or.inr rfl),fun k v => (t k).mp v⟩
  | @cut l α j h x y =>
    intro i w
    have t (k) : f k = j ↔ k ∈ α.zone := Set.ext_iff.mp y k
    rw [(t i).mpr w]
    exact ⟨rfl,fun k => (t k).symm⟩
  | merge _ _ a b => exact ⟨a,b⟩
  | rise _ a => exact a

theorem spot (x : i ∈ d.zone) (k : i ∈ c.hidden) :
    ∃ l' l α, d.Site l' α ∧ c.Site l α ∧ i ∈ α.zone ∧
      l' = l + (q (f i) - π (f i)) := by
  induction m with
  | empty => exact False.elim x
  | pair h _ _ =>
    rcases x with rfl|rfl
    · exact (h.2.2.2.1 k).elim
    exact (h.2.2.2.2 k).elim
  | @cut l' α j h _ t =>
    obtain ⟨l,v,e⟩ := h
    have r : f i = j := (Set.ext_iff.mp t i).mpr x
    exact ⟨l',l,α,⟨rfl,rfl⟩,v,x,by rw [r];exact e⟩
  | merge _ _ h g =>
    rcases x with x|x
    · obtain ⟨a,b,t,y,v,z⟩ := h x
      exact ⟨a,b,t,.inl y,v,z⟩
    obtain ⟨a,b,t,y,v,z⟩ := g x
    exact ⟨a,b,t,.inr y,v,z⟩
  | rise _ a => exact a x

theorem hidden (z : d.zone = c.zone) : d.hidden = c.hidden := by
  apply Set.Subset.antisymm
  · clear z
    induction m with
    | empty | pair => exact Set.empty_subset _
    | cut h =>
      obtain ⟨_,v,_⟩ := h
      exact v.below
    | merge _ _ a b => exact Set.union_subset a b
    | rise _ a => exact a
  intro i k
  obtain ⟨_,_,_,a,_,x,_⟩ := spot m (z.symm ▸ c.hidden_subset k) k
  exact a.below x

theorem site (u : c.Separate) (z : d.zone = c.zone) (y : c.Site l α) (b : i ∈ α.zone) :
    d.Site (l + (q (f i) - π (f i))) α := by
  obtain ⟨_,_,_,v,s,h,rfl⟩ := spot m (z.symm ▸ y.zone b) (y.below b)
  obtain ⟨rfl,rfl⟩ := unique u y s b h
  exact v

end Match

end NR15.Flag.Lobby
