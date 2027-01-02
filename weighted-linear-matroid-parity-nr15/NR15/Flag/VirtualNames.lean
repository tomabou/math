import NR15.Flag.VirtualBind
import NR15.Root.MdShelf
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit
open NR53.Branched NR53.Repair NR53.Repair.Actual NR53.Wedge NR53.Wedge.Spin
open NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Ledger
open NR53.Wedge.Spin.Deferred.Ledger.Columns NR15.Root.Weave
open Matrix Finset Skew Module
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n o k r t : ℕ} {b : Bool}
  {π π₁ p s : Fin n → ℤ} {ρ : Fin n → Fin n} {q : Fin n → ℕ}
  {α : Spin.Structure (Fin n)} {l : ℤ} {i j : Fin n}
  {c d : Upper (Fin n)} {κ : Archive F (Fin n)} {μ : Replace.Packet F}
  {Q : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)

open Queue
variable {V : Type} [Fintype V] [DecidableEq V]
  {Γ : V → Spin.Structure (Fin n)} {jv : V → Fin n} {door wt bot key : V → ℕ}
  {top : ℕ → ℕ} {time : V → ℤ} {g : V} {S : Finset V}
  {η : Archive F (Fin n)} {ν : Replace.Packet F}

variable {B : Base V n} {D : V → Act F n} {f : Fin n → Fin n}
local notation "emb" => Function.Embedding.refl (Fin n)


theorem synced_shift (e : Synced emb B D c ρ π s) (a : Room q r c)
    (b : Shift q c ρ π π₁) : Synced emb B D (place r c) ρ π₁ s := by
  refine ⟨e.valid,?_,by rw [hidden];exact e.all⟩
  intro g
  obtain ⟨l,α,h,p⟩ := e.hit g
  obtain ⟨t,w,f⟩ := a.origin h
  refine ⟨_,_,w,p.reach,p.zone,p.pin,?_,p.hue⟩
  intro i v
  have u : ρ i = (D g).pin := p.pin i v
  rw [b.cut i (h.below v),f i v,u]
  change _ = stretch _ _ _ i
  have y := p.fee i v
  simp only [Function.Embedding.refl_apply] at y
  simp only [stretch,y]
  split <;> omega

theorem moved_sync (e : Synced emb B D c ρ π s)
    (m : Upper.Align.Motion c d) : Synced emb B D d ρ π s := by
  obtain ⟨_,a,_,_,h,_⟩ := m.props
  refine ⟨e.valid,?_,by rw [← a];exact e.all⟩
  intro g
  obtain ⟨l,α,y,w⟩ := e.hit g
  exact ⟨l,α,(h l α).mp y,w⟩

def code (jv : V → Fin n) (g : V) := (jv g).val

structure Named (c : Upper (Fin n)) (ρ : Fin n → Fin n) (Γ : V → Spin.Structure (Fin n))
    (jv : V → Fin n) (time : V → ℤ) : Prop where
  inside : ∀ g, jv g ∈ (Γ g).zone
  uniq : ∀ g h, jv g ∈ (Γ h).zone → g = h
  name : ∀ g, ∀ i ∈ (Γ g).zone, ρ i = jv g
  hit : ∀ g, c.Site (time g) (Γ g)
  covers : ∀ l α, c.Site l α → ∃ g, α = Γ g ∧ time g = l

theorem names (e : Synced emb B D c ρ π s) (v : Upper.Build b c ρ π p s Q A) :
    ∃ Γ time, Named c ρ Γ (fun g => (D g).pin) time := by
  choose t a k y using e.hit
  have p₀ (g : V) : (D g).pin ∈ B.area g := (e.valid g).held.current
  refine ⟨a,t,fun g => ((y g).zone _).mp (p₀ g),?_,?_,k,?_⟩
  · intro g h u
    by_contra x
    exact Set.disjoint_left.mp (B.apart g h x) (p₀ g) (((y h).zone _).mpr u)
  · exact fun g i v => (y g).pin i v
  intro l α h
  obtain ⟨g,d⟩ := e.cover v l α h
  obtain ⟨rfl,rfl⟩ := site_unique v.separate h (k g)
    ((d.zone _).mp (p₀ g)) (((y g).zone _).mp (p₀ g))
  exact ⟨g,rfl,rfl⟩

namespace Named
variable (m : Named c ρ Γ jv time)
include m

theorem marked (g : V) : jv g ∈ c.hidden := (m.hit g).below (m.inside g)
theorem fixed (g : V) : ρ (jv g) = jv g := m.name _ _ (m.inside g)
theorem unique : Function.Injective jv := fun g h e => m.uniq g h (by rw [e];exact m.inside h)
theorem directory : Directory Γ jv (code jv) :=
  ⟨m.inside,m.uniq,fun _ _ e => m.unique (Fin.ext e)⟩
theorem sites :
    Ledger.Columns.Sites Γ (code jv) time (Ledger.Columns.lookup Γ (code jv)) c := by
  intro l α h
  obtain ⟨g,rfl,rfl⟩ := m.covers _ _ h
  exact ⟨g,rfl,rfl,(m.directory.lookup_eq rfl).symm⟩

theorem zone_mem (e : Synced emb B D c ρ π s)
    (h : i ∈ c.hidden) :
    ∃ g, i ∈ (Γ g).zone := by
  obtain ⟨g,w⟩ := e.all _ h
  obtain ⟨l,α,u,y⟩ := e.hit g
  obtain ⟨g₁,rfl,_⟩ := m.covers _ _ u
  exact ⟨g₁,(y.zone _).mp w⟩

theorem moved (f : Upper.Align.Motion c d) : Named d ρ Γ jv time := by
  obtain ⟨_,_,_,_,v,_⟩ := f.props
  exact ⟨m.inside,m.uniq,m.name,fun g => (v _ _).mp (m.hit g),
    fun l α h => m.covers _ _ ((v _ _).mpr h)⟩

theorem clock (a : Room q r c) {i : Fin n} (h : i ∈ (Γ g).zone) :
    q i = q (jv g) := by
  obtain ⟨_,_,t⟩ := a.origin (m.hit g)
  exact (t _ h).trans (t _ (m.inside g)).symm

end Named

end NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit

