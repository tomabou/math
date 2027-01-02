import NR15.Flag.PassBridge

/-! The archive inside one level is persistent. The numerical
record contains exactly one card per solved slot, the current
tag dictionary and one outcome per elapsed time. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {m : ℕ}
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) (Fin m)}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : (Fin m) → K} {pay : (Fin m) → ℤ}
    {Q : H → Tagged F (Fin N) (Fin m)}


open NR53.Phys.Bands
variable {x : Cabinet F} {g t : ℕ} {j : Fin N}



open NR53.Packing NR15.Tier NR15.Run
variable [DecidableEq F] {M : Fold.Panel F} {y : Publication F N (Fin m)}
    {d : Ledger F N (Fin m)} (r : Profile M x τ f)



variable {a : Fold.Slot x} {b₀ : Level.Sound N x}
open NR15.Tier

variable {Z Z' : TagTree.Array} {n n' v v' : ℕ} {u : Card} {θ : d.Slot → Fin N}
    (light : Paint x s)
    (leaves : Identifies M Z m)
    (room : max N m ≤ n)

namespace Bottom

open NR15.Tier.Fold
namespace Pass
variable {L ℓ t₀ j₀ k₀ : ℕ} {e : Fin L ≃ Fold.Bucket b₀ ℓ}
    {i₀ j₁ : Fin L}
    {ξ ξ' : Fold.Slot x → BasisAt F N} {γ γ' : Fold.Slot x → TagAt N}
    {ψ : BasisAt F N} {P₀ : Bundle.Packet} {o₁ : Outlet F} {W : Mem Card}


abbrev Archive (F : Type) := (Mem Card × TagTree.Array) × Mem (Outlet F)

def push (g : Archive F) (slot t : ℕ) (u : Outlet F) : Archive F :=
  ((store g.1.1 slot u.1.1,u.1.2),store g.2 t u)

def logged (b₀ : Level.Sound N x) (a : Fold.Slot x) (y : Publication F N (Fin m))
    (s : Fin N → ℤ) (n : ℕ) (W : Mem Card) (ξ : Fold.Slot x → BasisAt F N)
    (γ : Fold.Slot x → TagAt N) (ψ : BasisAt F N) (o : Outlet F) :=
  W a.val = o.1.1 ∧ ∃ d P θ Z,
    Solved b₀ a y s n W Z ξ γ ψ o d P θ ∧ Describes (hub b₀ a) d θ o.1.1 (ξ a) (γ a)

structure Running (b₀ : Level.Sound N x) (M : Fold.Panel F) (e : Fin L ≃ Fold.Bucket b₀ ℓ)
    (y : Publication F N (Fin m)) (s : Fin N → ℤ)
    (n : ℕ) (g : Archive F) (ξ : Fold.Slot x → BasisAt F N)
    (γ : Fold.Slot x → TagAt N) (ψ : BasisAt F N) (t : ℕ) : Prop where
  segment : t ≤ L
  room : max N m ≤ n
  leaves : Identifies M g.1.2 m
  ready : ∀ a, entered e t a → Printed x y s (top a) (hub b₀ a)
    (g.1.1 a.val) g.1.2 (address N n t) (limit b₀ a) (ξ a) (γ a)
  front : ∀ i : Fin L, Frontier b₀ (e i).val ξ ψ
  past : ∀ i : Fin L, i.val < t →
    logged b₀ (e i).val y s (address N n i.val) g.1.1 ξ γ ψ (g.2 i.val)

variable {G G' : Archive F}

structure Extends (e : Fin L ≃ Fold.Bucket b₀ ℓ) (t : ℕ) (G : Archive F)
    (ξ : Fold.Slot x → BasisAt F N) (γ : Fold.Slot x → TagAt N) (G' : Archive F)
    (ξ' : Fold.Slot x → BasisAt F N) (γ' : Fold.Slot x → TagAt N) : Prop where
  prior : ∀ a, entered e t a →
    G.1.1 a.val = G'.1.1 a.val ∧ ξ a = ξ' a ∧ γ a = γ' a
  scripts : ∀ i < t, G.2 i = G'.2 i

theorem Extends.refl : Extends e t G ξ γ G ξ γ :=
  ⟨fun _ _ => ⟨rfl,rfl,rfl⟩,fun _ _ => rfl⟩

theorem Extends.trans {G'' : Archive F}
    {ξ'' : Fold.Slot x → BasisAt F N} {γ'' : Fold.Slot x → TagAt N}
    (h : Extends e t G ξ γ G' ξ' γ') (q : Extends e t₀ G' ξ' γ' G'' ξ'' γ'') (b : t ≤ t₀) :
    Extends e t G ξ γ G'' ξ'' γ'' := by
  refine ⟨fun a m => ?_,fun i l => (h.scripts i l).trans (q.scripts i (l.trans_le b))⟩
  obtain ⟨f,y,z⟩ := h.prior a m
  obtain ⟨f',y',z'⟩ := q.prior a (entered_mono m b)
  exact ⟨f.trans f',y.trans y',z.trans z'⟩

def write {X : Type} (ξ : Fold.Slot x → X) (a : Fold.Slot x) (v : X) :=
  fun i => if i=a then v else ξ i

theorem written {a : Fold.Slot x} {u : BasisAt F N} {v : TagAt N}
    (q : a = (e i₀).val) : Extends e i₀.val G ξ γ (push G a.val i₀.val o₁)
        (write ξ a u) (write γ a v) := by
  refine ⟨?_,fun i l => (store_other G.2 o₁ l.ne).symm⟩
  intro j m
  have y : j ≠ a := fun h => new_slot e i₀ ((h.trans q) ▸ m)
  exact ⟨(store_other _ _ (mt Fin.ext y)).symm,(ite_eq_right y).symm,(ite_eq_right y).symm⟩

end Pass
end Bottom
end NR15.Flag.Ordered
