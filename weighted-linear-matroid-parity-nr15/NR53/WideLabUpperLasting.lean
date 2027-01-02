import NR53.WideLabUpperPrinted

/-! A cut retains a live row under every admissible change of pin. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "P" => (I → F) × Dual F (I → F)
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)

variable {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}

variable [DecidableEq I] {p s q t u d : I → ℤ} {w b : ℤ} {x y : Ext F (I → F)}
  {i j k a : I} {l : ℤ} {X Y : List I} {v : I → F}
  {T U : Ext F (I → F) →ₗ[F] Ext F (I → F)}
  {A : Form F (I → F)} {L : Set I}
variable [Fintype I] {M N : Submodule F (Ext F (I → F))}
  {G R : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
variable {p' s' q' t' : I → ℤ}
variable {J : Set I}
variable {b' w' : ℤ}
variable {A₀ A₁ C₀ C₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {Z Z' : List I}
variable {h : v j = 1} {δ : I → F} {P₀ Q₀ P₁ : FamilyOut F I}
  {D₀ D₁ : Set (Ext F (I → F))}
variable {Q₁ : FamilyOut F I} {π π' : I → ℤ}
  {z z' : Ext F (I → F)}
variable {α β : Structure I} {r : Bool}
namespace Upper
variable {c d₀ : Upper I} {ρ ρ' φ φ' : I → I}
variable {W : List I} {H K : Form F (I → F)} {Δ : Set I}
variable {J₀ J₁ C : Form F (I → F)} {R₀ R₁ : FamilyOut F I}
open Replace.Adaptive
variable [DecidableEq F] {o o' : ℕ} {σ : Session F I}
open scoped Classical

def Lasting (ρ : I → I) (s : I → ℤ) : Upper I → Prop
  | .real _ => True
  | .cut _ α => ∀ k ∈ α.zone, ∃ i ∈ α.zone, edge (ρ k) k s i ≠ -1
  | .merge c d => c.Lasting ρ s ∧ d.Lasting ρ s
  | .rise _ c => c.Lasting ρ s

theorem fee_twist (h : α.EvenFees π) (X : List I) : α.EvenFees (twist X π) := by
  induction α with
  | void => trivial
  | pair j i =>
    change (π i + π j) % 2 = 0 at h
    change (twist X π i + twist X π j) % 2 = 0
    unfold twist
    split <;> split <;> omega
  | merge _ _ a b => exact ⟨a h.1,b h.2⟩
  | stretchBy _ _ a => exact a h

theorem through_cut {a b : I} (p : I → ℤ)
    (u : i ∈ Z ↔ a ≠ b ∧ (i = a ∨ i = b)) (v : i ∉ W) :
    twist (Z++W) p i = edge a b p i := by
  simp only [twist,List.mem_append,or_iff_left v,u]
  by_cases e : a = b
  · simp [e]
  by_cases f : i = a
  · simp [edge,switch,f,e]
  by_cases g : i = b
  · simp [edge,switch,g,e,Ne.symm e]
  simp [edge,switch,f,g]

theorem edge_through (a b k : I) (s : I → ℤ) :
    edge b k (edge a b s) = edge a k s := by
  simp only [edge,switch_twice]

theorem Lasting.across (g : c.Lasting ρ s) (h : c.FitsLeaves π s)
    (m : c.Changed ρ ρ' Z) (o : ∀ i ∈ W, i ∉ c.zone) :
    c.Lasting ρ' (twist (Z++W) s) ∧ c.FitsLeaves (twist (Z++W) π) (twist (Z++W) s) := by
  induction c with
  | real α => exact ⟨trivial,fee_twist h _⟩
  | cut l α =>
    obtain ⟨a,d,b,e,t⟩ := m
    have y (p : I → ℤ) (i) (r : i ∈ α.zone) :
        twist (Z++W) p i = edge a b p i :=
      through_cut p (t _ r).2.2 (fun w => o _ w r)
    obtain ⟨i,k,u⟩ := g b e
    rw [(t b e).1] at u
    refine ⟨?_,⟨i,k,by rwa [y s i k]⟩,?_,h.2.2⟩
    · intro j q
      obtain ⟨x,f,w⟩ := g j q
      rw [(t j q).1] at w
      refine ⟨x,f,?_⟩
      rw [(t j q).2.1]
      have n : edge b j (twist (Z++W) s) x = edge b j (edge a b s) x := by
        have v (p q : I → ℤ) (e : p x = q x) : edge b j p x = edge b j q x := by
          simp [edge,switch,e]
        exact v _ _ (y s x f)
      rwa [n,edge_through]
    intro j q k u
    have z := h.2.1 j q k u
    unfold twist
    split <;> split <;> omega
  | merge c d r v =>
    obtain ⟨a,b⟩ := r g.1 h.1 m.1 (fun i q e => o i q (.inl e))
    obtain ⟨e,f⟩ := v g.2 h.2 m.2 (fun i q e => o i q (.inr e))
    exact ⟨⟨a,e⟩,b,f⟩
  | rise _ _ z => exact z g h m o

end Upper
end NR53.Wedge.Spin.Deferred
