import NR53.WideLabTrialQuestion
import NR53.WideLabTrialProbe
import NR53.WideLabUpperAnnotate

/-! Apply the physical answer with the branch's own order of delayed factors. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew

section
open scoped Classical
namespace Ledger
variable {F : Type} [Field F] [DecidableEq F]
  {n m : ℕ} {L S : Set (Fin n)} {p s : Fin n → ℤ} {a b i j : Fin n}
  {M : (Fin n → F) ≃ₗ[F] (Fin n → F)}
  {A Z : Form F (Fin n → F)} {G : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r t ℓ : ℕ} {l : ℤ} {u : Ids}
  {Y X : Type} {J : Type*} {T : J → ℝ}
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
open Circuit
variable {Y₀ : Type} [Fintype Y₀] [DecidableEq Y₀]
  {ε : Fin m ↪ Y₀} {slots : Slots V ε}
variable {ε₀ : Fin n ↪ Y₀} {slots₀ : Slots V ε₀}
variable {Λ : Set (Fin m)} {j₃ : Y₀} {K : Form F (Y₀ → F)}
  {g₀ : Fin m → F} {f₀ : Dual F (Y₀ → F)}
  {r₃ : Session F (Fin m)} {r₄ : ℕ → ℤ} {Δ : Set (Fin m)} {idx : ℕ}

theorem Question.use {w d : ℤ}
    (h : Question e slots₀ B U D l₁ H r₃ r₄ Δ idx Λ w d l (tipForm A₀ j₀))
    (z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀)
    (ok : ∀ g, B.legal g (D g)) (a : l₀.Nodup)
    (c : ClosedCuts e B Λ l₀.toFinset) (t : CutList l₁)
    (sp : Spin A₀) (one : A₀ 1 = 1)
    (b : ∀ i ∈ Λ, ∀ j ∈ Λ, physical (form A₀) i j = physical H i j) :
    Redo r₃ r₄ Δ idx Λ w d l j₀ ((chain z.base U₀ δ₀ l₀).trans A₀) := by
  refine ⟨h.valid,h.zone,h.time,h.price,h.grade,?_⟩
  intro X Y k n u e v vacant remote
  have ans := h.request _ _ a c n u
  obtain ⟨m,r⟩ := c.sample z ok a rfl t slots₀ sp one b n (fun _ i => ((u _).mp i).1) j₀
  exact ans.apply ((z.chain_spin _).chain sp) r m e v vacant remote

def Complete (e : Fin m ↪ Fin n) (B : Base V n) (c : Upper (Fin m)) :=
  ∀ i ∈ c.zone, ∀ g, e i ∈ B.area g → i ∈ c.hidden

theorem Filled.closed (f : Filled Γ c β S₀)
    (z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀)
    (h : Complete e B c) : ClosedCuts e B c.zone S₀ := by
  constructor
  · intro g m i p
    apply c.hidden_subset
    apply f.subset m
    rw [z.zone]
    exact p
  intro i p g y
  obtain ⟨k,u,b⟩ := f.complete (h i p g y)
  rw [z.zone] at b
  by_contra j
  exact Set.disjoint_left.mp (B.apart g k (show g ≠ k from by rintro rfl;exact j u)) y b

end Ledger
end

/-! Read the physical trace of the upper forest in the presence of virtual leaves. -/
section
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
variable {κ : Archive F I}
variable {Dₐ : Matrix I I F}

theorem Kept.observe {α : Upper I} (c : Kept κ.Known r o α ρ π p s P₀ A₀)
    (eq : ∀ i ∈ α.zone, π i = π' i ∧ s i = s' i)
    (g : FitsInside α.full A₀ Dₐ) (pre : Spin C₀) (co : Confined C₀ J)
    (dis : Disjoint J α.zone) (showing : κ.Shows o C₀) :
    Kept (Probe κ π' s' Dₐ) r o α ρ π p s P₀ A₀ ∧ κ.Shows (o+α.nodes) (C₀.trans A₀) := by
  induction c generalizing C₀ J with
  | real h =>
    obtain ⟨q,e⟩ := h.observe eq g pre co dis showing
    exact ⟨.real q,e⟩
  | cut d h k v m => exact ⟨.cut d h k v m,showing⟩
  | @merge idx α β ρ π p s P₀ Q₀ A₀ R l r d ih ik =>
    have ga := l.clean.build
    have gb := r.clean.build
    obtain ⟨a,b⟩ := g.join ga.confined gb.confined d
    have left : Disjoint J α.zone := dis.mono_right Set.subset_union_left
    have right : Disjoint J β.zone := dis.mono_right Set.subset_union_right
    obtain ⟨v,t⟩ := ih (fun i h => eq i (.inl h)) a pre co left showing
    obtain ⟨w,u⟩ := ik (fun i h => eq i (.inr h)) b (pre.chain ga.operator)
      (co.join ga.confined) (Set.disjoint_union_left.mpr ⟨right,d⟩) t
    rw [nodes,← Nat.add_assoc]
    exact ⟨.merge v w d,u⟩
  | @raise idx α ρ π p s P₀ A₀ l j v h A d pos u y leg off cross small range valid req ih =>
    have a := d.clean.build
    obtain ⟨w,t⟩ := ih eq (a.down g cross) pre co dis showing
    have x := isolated (h:=h) u off small
    obtain ⟨b,z⟩ := req.compute a.operator a.confined co pre dis t x.remote u
    rw [nodes,← Nat.add_assoc]
    exact ⟨.raise w pos u y leg off cross small range valid
      ⟨req,eq,z,fun i e j f => g i j ⟨e,f⟩⟩,b⟩
  | adjust _ o e ih =>
    obtain ⟨a,b⟩ := ih (fun i h => ⟨(e i h).1.trans (eq i h).1,(e i h).2.2.1.trans (eq i h).2⟩) g pre co dis showing
    exact ⟨.adjust a o e,b⟩

end Upper
end

/-! A request at an upper position is answered for every admissible ordering of its marked axes. -/
section
open scoped Classical
namespace Ledger
variable {F : Type} [Field F] [DecidableEq F]
  {n m : ℕ} {L S : Set (Fin n)} {p s : Fin n → ℤ} {a b i j : Fin n}
  {M : (Fin n → F) ≃ₗ[F] (Fin n → F)}
  {A Z : Form F (Fin n → F)} {G : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r t ℓ : ℕ} {l : ℤ} {u : Ids}
  {Y X : Type} {J : Type*} {T : J → ℝ}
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
open Circuit
variable {Y₀ : Type} [Fintype Y₀] [DecidableEq Y₀]
  {ε : Fin m ↪ Y₀} {slots : Slots V ε}
variable {ε₀ : Fin n ↪ Y₀} {slots₀ : Slots V ε₀}
variable {Λ : Set (Fin m)} {j₃ : Y₀} {K : Form F (Y₀ → F)}
  {g₀ : Fin m → F} {f₀ : Dual F (Y₀ → F)}
  {r₃ : Session F (Fin m)} {r₄ : ℕ → ℤ} {Δ : Set (Fin m)} {idx : ℕ}
variable {κ : Archive F (Fin m)} {top : ℕ → ℕ} {bottom : V → ℕ} {time : V → ℤ}
  {o₀ : ℕ} {v₁ : Fin m → F}
  {w₁ w₂ : ℤ}

def UpperAnswers (z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀)
    (κ : Archive F (Fin m)) (π₁ χ₂ : Fin m → ℤ) (H : Form F (Fin m → F))
    (top : ℕ → ℕ) (r₃ : Session F (Fin m)) (r₄ : ℕ → ℤ) (Δ : Set (Fin m)) :=
  ∀ ⦃o Λ π p s l j v A₀⦄, Probe κ π₁ χ₂ (physical H) o Λ π p s l j v A₀ →
    Spin A₀ → Confined A₀ Λ → j ∈ Λ →
    ∀ ⦃l₀⦄, List.Nodup l₀ → ClosedCuts e B Λ l₀.toFinset →
    Redo r₃ r₄ Δ (top o) Λ (p j) (s j) l j ((chain z.base U₀ δ₀ l₀).trans A₀)

theorem upper_answers (z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀)
    (ok : ∀ g, B.legal g (D g)) (t : CutList l₁)
    (given : ∀ o, o < κ.count → ∀ j, (κ.flags o).1 = (κ.axes j).val →
      ∀ f : Dual F (Fin m → F), (∀ i, κ.past o i = f (axis F i)) →
        Question e slots₀ B U D l₁ H r₃ r₄ Δ (top o) {i | κ.zone o i}
          (κ.flags o).2.2.1 (χ₂ j) (κ.flags o).2.2.2.1 f) :
    UpperAnswers z κ π₁ χ₂ H top r₃ r₄ Δ := by
  intro o Λ π p s l j v A₀ b sp co h l₀ n c
  have g := given _ b.old.valid _ b.old.pin _ b.tip
  rw [show {i | κ.zone o i} = Λ from Set.ext b.old.area,b.old.time,
    b.old.base,← (b.same j h).2] at g
  exact g.use z ok n c t sp co.one b.contact

/-! Offsets of upper records and each previously frozen lower tree in the restored postorder. -/
inductive Sequence (Γ : V → Spin.Structure (Fin m)) (top : ℕ → ℕ)
    (bottom : V → ℕ) (time : V → ℤ) :
    ℕ → ℕ → Upper (Fin m) → Spin.Structure (Fin m) → Finset V → Prop
  | real {o idx : ℕ} {a : Spin.Structure (Fin m)}
      (u : ∀ j < a.nodes, top (o+j) = idx+j) :
      Sequence Γ top bottom time o idx (.real a) a ∅
  | cut {o idx : ℕ} {a : Spin.Structure (Fin m)} {l : ℤ} {g : V}
      (v : a.zone = (Γ g).zone) (h : bottom g = idx) (u : time g = l) :
      Sequence Γ top bottom time o idx (.cut l a) (.stretchBy l (Γ g)) {g}
  | merge {o idx : ℕ} {c d : Upper (Fin m)}
      {a b : Spin.Structure (Fin m)} {S T : Finset V}
      (u : Sequence Γ top bottom time o idx c a S)
      (v : Sequence Γ top bottom time (o+c.nodes) (idx+a.nodes) d b T)
      (sep : Disjoint S T) :
      Sequence Γ top bottom time o idx (.merge c d) (.merge a b) (S ∪ T)
  | rise {o idx : ℕ} {c : Upper (Fin m)} {a : Spin.Structure (Fin m)}
      {l : ℤ} {S : Finset V}
      (u : Sequence Γ top bottom time o idx c a S) (v : top (o+c.nodes) = idx+a.nodes) :
      Sequence Γ top bottom time o idx (.rise l c) (.stretchBy l a) S

theorem Sequence.filled (d : Sequence Γ top bottom time o₀ idx c β S₀) :
    Filled Γ c β S₀ := by
  induction d with
  | real => exact .real _
  | cut e => exact .cut e
  | merge _ _ d h g => exact .merge h g d
  | rise _ _ h => exact .rise h

/-! The lower tree includes exactly one delayed operator and the positive stretch over the current pin. -/
def LowerAnswers (_z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀)
    (bottom : V → ℕ) (time : V → ℤ)
    (r₃ : Session F (Fin m)) (r₄ : ℕ → ℤ) (Δ : Set (Fin m)) :=
  ∀ g, 0 < time g →
    let a := j₁ g
    let b := (δ₀ g).pin
    let p := B.price g ∘ e
    let s := B.side ∘ e
    let v := stretch (edge a b p) b (time g)
    let u := edge a b s
    Booked r₃ r₄ Δ (bottom g) (τ₀ ∘ e) (remnant e B D P) {g}
      (.stretchBy (time g) (Γ g)) (Γ g).zone (π₀ ∘ e) s v u (gap a b p) (gap a b s)
      (leaf F v u b (Γ g).zone) (LinearEquiv.refl F _) ((U₀ g).trans ((δ₀ g).op a))

def Assembled (z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀)
    (r₃ : Session F (Fin m)) (r₄ : ℕ → ℤ) (Δ : Set (Fin m)) (idx : ℕ)
    (c : Upper (Fin m)) (β : Spin.Structure (Fin m)) (S : Finset V)
    (π₁ χ₂ τ χ : Fin m → ℤ) (Q : FamilyOut F (Fin m)) (A₀ : Op) :=
  ∃ l : List V, l.Nodup ∧ l.toFinset = S ∧
    Booked r₃ r₄ Δ idx (τ₀ ∘ e) (remnant e B D P) (↑S : Set V)
      β c.hidden π₁ χ₂ τ χ (∑ g ∈ S, amounts B D g) (∑ g ∈ S, weights B D g)
      Q A₀ ((chain z.base U₀ δ₀ l).trans A₀)

end Ledger
end

end NR53.Wedge.Spin.Deferred
