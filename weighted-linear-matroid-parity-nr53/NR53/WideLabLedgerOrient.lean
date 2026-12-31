import NR53.WideLabLedgerDerived

/-! At a virtual leaf the stored pin and the visible pin produce identical prices, signs and labelled sockets. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew
open scoped Classical
namespace Ledger

section
variable {F : Type} [Field F] [DecidableEq F]
  {n m : ℕ} {L S : Set (Fin n)} {p s : Fin n → ℤ} {a b i j : Fin n}
  {M : (Fin n → F) ≃ₗ[F] (Fin n → F)}
  {A Z : Form F (Fin n → F)} {G : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r t ℓ : ℕ} {l : ℤ} {u : Ids} {flags : Mem Bool}
  {Y X : Type} {J : Type*} {T : J → ℝ}
variable {d : Patch F} {y : Leaf F} {p₀ : Mem ℤ}
open Branched
variable {α : Addresses} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m} {σ : Fin m → Bool}
variable {o : Order F} {v : Log F} {w : J → Order F}
variable {V : Type} [Fintype V] {g : V} {b₀ : ℕ}
variable {B : Base V n} {D : V → Act F n} {k : ℕ}
open Crop
variable {c : Upper (Fin m)} {β : Spin.Structure (Fin m)}
  {ρ φ ψ : Fin m → Fin m} {π χ τ χ₁ : Fin m → ℤ} {H : Form F (Fin m → F)}
  {c' : Upper (Fin t)} {ρ' : Fin t → Fin t} {π' χ' : Fin t → ℤ}
variable {D' : V → Act F n} {Z₀ W : List (Fin m)}
variable {i₀ j₀ a₀ b₀ : Fin m} {d₁ : Act F n} {d₂ : Act F m}
open Wedge.Recover
variable [DecidableEq V]
variable {p₁ : ℕ} {τ₀ : Fin n → Fin p₁ → Prop} {P : V → Tagged F (Fin n) (Fin p₁)}
  {π₀ : Fin n → ℤ} {γ : V → Spin.Structure (Fin n)}
  {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {Γ : V → Spin.Structure (Fin m)}
  {U₀ : V → Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {δ₀ : V → Act F m} {j₁ : V → Fin m}
local notation "Op" => Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)
variable {r₀ : Bool} {a₁ : Upper (Fin m)} {l₀ l₁ : List V} {I₀ I₁ : Set V}
  {Q Q' : FamilyOut F (Fin m)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
variable {a₂ : Spin.Structure (Fin m)} {S₀ S₁ : Finset V}
  {π₁ χ₂ p₂ s₂ : Fin m → ℤ}
variable {z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀}

set_option maxHeartbeats 1100000 in
theorem Derived.cut (z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀)
    (h : Hinged e B D (.cut l β) ρ π χ π₀ π₁ χ₂)
    (y : 0 < l) (u : j₀ ∈ β.zone) (a : ∀ i ∈ β.zone, ρ i = j₀)
    (b : ∀ i ∈ β.zone, π i = τ i) :
    Derived z (.cut l β) π₁ χ₂ τ χ (leaf F τ χ j₀ β.zone) (LinearEquiv.refl F _) := by
  obtain ⟨g,v⟩ := h.covered l β ⟨rfl,rfl⟩
  have eq : β.zone = (Γ g).zone := by
    rw [z.zone]
    exact Set.ext (fun i => (v.zone i).symm)
  have j : j₀ = (δ₀ g).pin := e.injective (by
    rw [← (z.both g).pin,← v.pin j₀ u,a j₀ u])
  let p := stretch (edge (j₁ g) (δ₀ g).pin (B.price g ∘ e)) (δ₀ g).pin l
  let s := edge (j₁ g) (δ₀ g).pin (B.side ∘ e)
  have price (i) (m : i ∈ β.zone) : p i = τ i := by
    have t := v.fee i m
    rw [z.entry,(z.both g).pin] at t
    rw [← b i m,t]
    change p i = (stretch (edge (e (j₁ g)) (e (δ₀ g).pin) (B.price g)) (e (δ₀ g).pin) l ∘ e) i
    rw [stretch_at,edge_at]
  have color (i) (m : i ∈ β.zone) : s i = χ i := by
    rw [v.hue i m,z.entry,(z.both g).pin]
    change s i = (edge (e (j₁ g)) (e (δ₀ g).pin) B.side ∘ e) i
    rw [edge_at]
  refine ⟨_,{g},[g],.cut eq,by simp,by simp,?_⟩
  rw [sum_singleton,sum_singleton,coe_singleton,amounts,weights,z.entry,(z.both g).pin,
    gap_at,gap_at,Upper.hidden,← leaf_change u price color,j,eq]
  have o : ∀ i, (B.side ∘ e) i % 2 = 1 := fun i => z.original.odd (e i)
  apply ((z.loaded g).all l y).adjust o (edge_odd o _ _)
  intro i v
  have m : i ∈ β.zone := eq.symm ▸ (show i ∈ (Γ g).zone from v)
  exact ⟨(h.enclave i m).1.symm,(h.enclave i m).2.symm,price i m,color i m⟩

/-! A product on a right component can be commuted past the old visible operator of a left component. -/
theorem Filled.disjoint (u : Filled Γ c β S₀) (v : Filled Γ a₁ a₂ S₁)
    (z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀)
    (sep : Disjoint c.zone a₁.zone) : Disjoint S₀ S₁ := by
  apply Finset.disjoint_left.mpr
  intro g a b
  have t : j₁ g ∈ (Γ g).zone := by
    rw [z.zone,Set.mem_preimage,← z.entry]
    exact B.mem g
  exact Set.disjoint_left.mp sep (c.hidden_subset (u.subset a t))
    (a₁.hidden_subset (v.subset b t))

theorem Shelved.factor (z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀)
    (h : Filled Γ a₁ a₂ S₁) (v : l₁.toFinset = S₁)
    (sep : Disjoint c.zone a₁.zone) (f : Confined A₀ c.zone)
    (l₀ : List V) (A₁ : Op) :
    (chain z.base U₀ δ₀ (l₀++l₁)).trans (A₀.trans A₁) =
      ((chain z.base U₀ δ₀ l₀).trans A₀).trans ((chain z.base U₀ δ₀ l₁).trans A₁) := by
  rw [chain_append]
  apply LinearEquiv.ext
  intro x
  simp only [LinearEquiv.trans_apply]
  apply congrArg A₁
  refine z.pass_all ?_ f.inside f.remote _
  intro g m
  rw [← z.zone]
  exact sep.symm.mono_left ((h.subset (v ▸ List.mem_toFinset.mpr m)).trans a₁.hidden_subset)

/-! Add the hidden price and sign shifts on a disjoint merge and concatenate the chain. -/
set_option maxHeartbeats 780000 in
theorem Derived.join (u : Derived z c π₁ χ₂ τ χ Q A₀)
    (v : Derived z a₁ π₁ χ₂ τ χ Q' A₁)
    (sep : Disjoint c.zone a₁.zone) (f : Confined A₀ c.zone)
    (o : ∀ i, χ₂ i % 2 = 1) (y : ∀ i, χ i % 2 = 1) :
    Derived z (.merge c a₁) π₁ χ₂ τ χ (combine Q Q') (A₀.trans A₁) := by
  obtain ⟨a,S,l,g,n,t,r⟩ := u
  obtain ⟨b,T,k,h,m,w,s⟩ := v
  have d := g.disjoint h z sep
  refine ⟨_,_,l++k,.merge g h d,?_,by rw [List.toFinset_append,t,w],?_⟩
  · apply List.nodup_append.mpr
    refine ⟨n,m,?_⟩
    intro i p j q e
    subst j
    exact Finset.disjoint_left.mp d (t ▸ List.mem_toFinset.mpr p) (w ▸ List.mem_toFinset.mpr q)
  rw [sum_union d,sum_union d,coe_union,z.factor h w sep f]
  have u : Disjoint a.zone b.zone := by rw [← g.zone,← h.zone];exact sep
  exact r.join s (Set.disjoint_left.mpr fun _ a b => Finset.disjoint_left.mp d a b) u o y

/-! The composed lower chain is unchanged at each genuine upper parent. -/
theorem Derived.rise {v : Fin m → F} {t : v j₀ = 1}
    (u : Derived z c π₁ χ₂ τ χ Q A₀) (o : ∀ i, χ₂ i % 2 = 1) (y : ∀ i, χ i % 2 = 1)
    (b : 0 < l) (pin : j₀ ∈ c.zone) (g : Legal τ χ H) (w : Allowed τ χ j₀ v)
    (off : Confined (liftAt H j₀ v t) c.zone)
    (f : Realizes (stretch τ j₀ l) χ (installed Q τ H j₀ v) (stars F j₀ c.zone)) :
    Derived z (.rise l c) π₁ χ₂ (stretch τ j₀ l) χ
      (installed Q τ H j₀ v) (A₀.trans (liftAt H j₀ v t)) := by
  obtain ⟨a,S,k,h,n,m,r⟩ := u
  rw [h.zone] at pin off f
  exact ⟨_,_,k,.rise h,n,m,r.rise o y b pin g w off f⟩

theorem Derived.adjust (u : Derived z c π₁ χ₂ τ χ Q A₀)
    (o : ∀ i, χ₂ i % 2 = 1) (y : ∀ i, χ i % 2 = 1)
    (w : ∀ i ∈ c.zone, τ i = p₂ i ∧ χ i = s₂ i) :
    Derived z c π₁ χ₂ p₂ s₂ Q A₀ := by
  obtain ⟨a,S,k,h,n,m,r⟩ := u
  rw [h.zone] at w
  exact ⟨a,S,k,h,n,m,r.adjust o y (fun i t => ⟨rfl,rfl,w i t⟩)⟩

/-! For every enumeration the certificate for the actual labels and the graded semantics have the same operator. -/
set_option maxHeartbeats 900000 in
theorem derive (z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀)
    (b : Upper.Build r₀ c ρ π τ χ Q A₀)
    (h : Hinged e B D c ρ π χ π₀ π₁ χ₂) :
    Derived z c π₁ χ₂ τ χ Q A₀ := by
  induction b with
  | real b => exact .ground z h b
  | cut a b q f _ => exact .cut z h a b q f
  | merge b _ sep x y =>
    exact (x (h.first sep)).join (y (h.second sep)) sep b.confined h.odd h.sign
  | @raise c ρ π p s Q A₀ l j v pin H _ a m g r off small _ f ih =>
    exact (ih h.child).rise h.odd h.sign a m r g (isolated (h:=pin) m off small) (f l a)
  | adjust _ o eq ih =>
    exact (ih (h.before o (fun i m =>
      ⟨(eq i m).1,(eq i m).2.2⟩))).adjust h.odd o
      (fun i m => ⟨(eq i m).2.1,(eq i m).2.2.1⟩)

theorem Shelved.surface (z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀)
    (h : Synced e B D c ρ π χ)
    (b : Upper.Build r₀ c ρ π τ χ Q A₀)
    (o : ∀ i, χ i % 2 = 1) (a : l₀.Nodup) (t : l₀.toFinset = univ) :
    ∃ β, Filled Γ c β univ ∧
      Surface (τ₀ ∘ e) (remnant e B D P) Set.univ β c.hidden
        (blend e c π₀ π) (blend e c B.side χ) τ χ (∑ g, amounts B D g)
        (∑ g, weights B D g) Q A₀ ((chain z.base U₀ δ₀ l₀).trans A₀) := by
  obtain ⟨β,S,l,f,n,y,r⟩ := derive z b (h.hinged b z.original.odd o π₀)
  have all := f.all z h
  subst S
  have eq := z.reorder n a (fun g => by rw [← List.mem_toFinset,← List.mem_toFinset (l:=l₀),t]; exact congrArg (g ∈ ·) all |>.to_iff)
  rw [all] at f r
  rw [eq,coe_univ] at r
  exact ⟨β,f,r⟩

/-! Every ordinary pair has one side, including those inside each uncontracted lower structure. -/
theorem Filled.oriented (u : Filled Γ c β S₀) (d : c.Separate) (s : c.uniform χ)
    (w : ∀ g, (Γ g).uniform (B.side ∘ e)) (h : Hinged e B D c ρ π χ π₀ π₁ χ₂) :
    β.uniform χ₂ := by
  induction u with
  | real a =>
    exact Structure.uniform.congr (α:=a) s
      (fun i t => (h.ordinary i t (by simp [Upper.hidden])).2.symm)
  | @cut l β g f =>
    apply Structure.uniform.congr (w g)
    intro i m
    exact (h.enclave i (show i ∈ β.zone by rwa [f])).2.symm
  | merge _ _ _ a b => exact ⟨a d.1 s.1 (h.first d.2.2),b d.2.1 s.2 (h.second d.2.2)⟩
  | rise _ a => exact a d s h.child

theorem blend_ordinary (h : i₀ ∉ c.hidden) :
    blend e c p π i₀ = π i₀ := ite_eq_right h

theorem blend_hidden (h : i₀ ∈ c.hidden) :
    blend e c p π i₀ = p (e i₀) := ite_eq_left h

theorem blend_odd (h : ∀ i, s i % 2 = 1) (t : ∀ i, χ i % 2 = 1)
    (e : Fin m ↪ Fin n) (c : Upper (Fin m)) :
    ∀ i, blend e c s χ i % 2 = 1 := by
  intro i
  by_cases v : i ∈ c.hidden
  · rw [blend_hidden v,h]
  rw [blend_ordinary v,t]

theorem Filled.off (u : Filled Γ c β S₀)
    (i : Fin m) (m : i ∉ β.zone) : blend e c p π i = π i :=
  blend_ordinary (fun v => m (u.zone ▸ c.hidden_subset v))

end

/-! Expose the current contact table at original addresses and extend deleted coordinates by zero. -/
section
variable {F : Type} [Field F] [DecidableEq F]
  {n m : ℕ} {L S : Set (Fin n)} {p s : Fin n → ℤ} {a b i j : Fin n}
  {M : (Fin n → F) ≃ₗ[F] (Fin n → F)}
  {A Z : Form F (Fin n → F)} {G : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r t ℓ : ℕ} {l : ℤ} {u : Ids}
  {Y X : Type} {J : Type*} {T : J → ℝ}
variable {d : Patch F} {y : Leaf F} {p₀ : Mem ℤ}
open Branched
variable {α : Addresses} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m} {σ : Fin m → Bool}
variable {o : Order F} {v : Log F} {w : J → Order F}
variable {V : Type} [Fintype V] {g : V} {b₀ : ℕ}
variable {B : Base V n} {D : V → Act F n} {k : ℕ}
open Crop
variable {c : Upper (Fin m)} {β : Spin.Structure (Fin m)}
  {ρ φ ψ : Fin m → Fin m} {π χ τ χ₁ : Fin m → ℤ} {H : Form F (Fin m → F)}
  {c' : Upper (Fin t)} {ρ' : Fin t → Fin t} {π' χ' : Fin t → ℤ}
variable {D' : V → Act F n} {Z₀ W : List (Fin m)}
variable {i₀ j₀ a₀ b₀ : Fin m} {d₁ : Act F n} {d₂ : Act F m}
open Wedge.Recover
variable [DecidableEq V]
variable {p₁ : ℕ} {τ₀ : Fin n → Fin p₁ → Prop} {P : V → Tagged F (Fin n) (Fin p₁)}
  {π₀ : Fin n → ℤ} {γ : V → Spin.Structure (Fin n)}
  {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {Γ : V → Spin.Structure (Fin m)}
  {U₀ : V → Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {δ₀ : V → Act F m} {j₁ : V → Fin m}
local notation "Op" => Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)
variable {r₀ : Bool} {a₁ : Upper (Fin m)} {l₀ l₁ : List V} {I₀ I₁ : Set V}
  {Q Q' : FamilyOut F (Fin m)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
variable {a₂ : Spin.Structure (Fin m)} {S₀ S₁ : Finset V}
  {π₁ χ₂ p₂ s₂ : Fin m → ℤ}
variable {z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀}
open Branched.Rescan.Period Front Phys Phys.Bands.Level Packing Recovery
open NR53.Wedge.Spin.Deferred.Blocks

abbrev Window (F : Type) := Links × Flip.Board F

namespace Window
variable (x : Window F)

def visible (i : ℕ) :=
  decide (x.1.2.2 i < x.2.1) && decide (x.1.2.1 (x.1.2.2 i) = i)
def lit (i : ℕ) := x.visible i && x.2.2.1 (x.1.2.2 i)
def flags : Mem Bool := tab false x.1.1 x.lit
def slots : Ids := enumerate x.lit x.1.1
def atCell (i j : ℕ) :=
  if x.visible j then x.2.2.2 (x.1.2.2 i) (x.1.2.2 j) else 0
def stripe (i : ℕ) := tab 0 x.1.1 (x.atCell i)
def grid : Grid F := index x.slots (fun _ => 0) x.stripe

end Window

structure Visible (x : Window F) (e : Fin m ↪ Fin n)
    (σ : Fin m → Bool) (H : Form F (Fin m → F)) : Prop where
  carries : Carries x.1 e
  board : Flip.Encodes x.2 (physical H) σ

end

end Ledger

end NR53.Wedge.Spin.Deferred
