import NR15.Root.MdSignals
import NR15.Root.MdPrep
import NR53.WideLabTrialRejoin
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew
open Wedge.Recover Ledger
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {m : ℕ}
variable {r₀ : Bool} {g : V}
  {B : Base V m} {D : V → Act F m} {θ ρ : (Fin m) → (Fin m)} {π₀ π χ τ π₁ χ₂ p₂ s₂ : (Fin m) → ℤ}
  {l : ℤ} {j₀ i₀ : (Fin m)} {H : Form F ((Fin m) → F)}
  {Γ : V → Upper (Fin m)} {U : V → (Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F))} {P : V → Tagged F (Fin m) (Fin m)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin m)} {β : Spin.Structure (Fin m)}
  {Q Q' : FamilyOut F (Fin m)}
  {A₀ A₁ G₀ G₁ : Ext F ((Fin m) → F) ≃ₗ[F] Ext F ((Fin m) → F)}

variable {z : Storage B D θ π₀ Γ U P}

open Replace.Adaptive
open scoped Classical
variable {r₃ : Session F (Fin m)} {r₄ : ℕ → ℤ} {Δ : Set (Fin m)} {idx : ℕ}
variable {κ : Archive F (Fin m)} {top : ℕ → ℕ} {bottom : V → ℕ} {time : V → ℤ}
  {o₀ : ℕ} {v₁ : Fin m → F}
  {w₁ w₂ : ℤ}

local notation "Op" => Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)

open Crop Circuit
variable {Y₀ : Type} [Fintype Y₀] [DecidableEq Y₀]
  {ε₀ : Fin m ↪ Y₀} {slots₀ : Slots V ε₀}
variable {Λ : Set (Fin m)} {j₃ : Y₀} {K : Form F (Y₀ → F)}
  {g₀ : Fin m → F} {f₀ : Dual F (Y₀ → F)}
  {Z₀ : List (Fin m)} {φ : Fin m → Fin m}
local notation "e₀" => (Function.Embedding.refl (Fin m))


variable {O : V → FamilyOut F (Fin m)} {α : Spin.Structure (Fin m)}
  {a b : Check F (Fin m)} {κ₀ : Archive F (Fin m)}
  {H₀ : Form F (Fin m → F)} {start : V → ℕ}

def Readdress (a b : Check F (Fin m)) (o i size : ℕ) :=
  ∀ k, k < size → ∀ ⦃L π p s l j v B⦄, j ∈ L → Confined B L → a (o+k) L π p s l j v B → b (i+k) L π p s l j v B

theorem Readdress.left {z w : ℕ} (e : Readdress a b o₀ idx (z+w)) :
    Readdress a b o₀ idx z := fun k h => e _ (by omega)

theorem Readdress.right {z w : ℕ} (e : Readdress a b o₀ idx (z+w)) :
    Readdress a b (o₀+z) (idx+z) w := by
  intro k h
  simp only [Nat.add_assoc]
  exact e _ (by omega)

theorem regular_move (t : Spin.Taped a r₀ o₀ α π τ χ Q A₀)
    (e : Readdress a b o₀ idx α.nodes) : Spin.Taped b r₀ idx α π τ χ Q A₀ := by
  induction t generalizing idx with
  | void => exact .void
  | pair d v a => exact .pair d v a
  | merge _ _ d x y => exact .merge (x e.left) (y e.right) d
  | @raise o α π p s Q T l j v pin A old a h w g f u t l z ih =>
    exact .raise (ih e.left) a h w g f u t l (e α.nodes (Nat.lt_succ_self _) h (old.built.confined.thenOp (isolated (h:=pin) h f u)) z)
  | adjust _ t g y => exact .adjust (y e) t g

theorem active_move (t : Upper.Taped a r₀ o₀ c ρ π τ χ Q A₀)
    (e : Readdress a b o₀ idx c.nodes) : Upper.Taped b r₀ idx c ρ π τ χ Q A₀ := by
  induction t generalizing idx with
  | real m => exact .real (regular_move m e)
  | cut d h n v a => exact .cut d h n v a
  | merge _ _ d x y => exact .merge (x e.left) (y e.right) d
  | @raise o c ρ π p s Q T l j v pin A old a h w g f u t l z ih =>
    exact .raise (ih e.left) a h w g f u t l (e c.nodes (Nat.lt_succ_self _) h (old.built.confined.thenOp (isolated (h:=pin) h f u)) z)
  | adjust _ t g y => exact .adjust (y e) t g

theorem requests
    (u : ∀ k, k < c.nodes → LowerRequest e₀ κ₀ π₀ χ₂ H₀ r₃ r₄ Δ (o₀+k) (idx+k)) :
    Readdress (Probe κ₀ π₀ χ₂ (Spin.physical H₀)) (LocalRead r₃ r₄ Δ) o₀ idx c.nodes := by
  intro k h L π p s l j v B t co f
  exact LowerRequest.check (whereAt:=fun _ => idx+k) (u k h) f rfl t j rfl B (self_tracks _) co

def Tick (B : Base V m) (D : V → Act F m) (Γ : V → Upper (Fin m))
    (U : V → Op) (slots : Slots V ε₀) (l₁ : List V) (H : Form F (Fin m → F))
    (r₃ : Session F (Fin m)) (r₄ : ℕ → ℤ) (Δ : Set (Fin m))
    (bottom : V → ℕ) (time : V → ℤ) (g : V) :=
  let a := B.axis g
  let b := (D g).pin
  Question e₀ slots B U D l₁ H r₃ r₄ Δ (bottom g + (Γ g).nodes) (Γ g).zone
    (edge a b (B.price g) b) (edge a b B.side b)
    (time g) (tipForm (LinearEquiv.refl _ _) b)

theorem Storage.tick (z : Storage B D θ π₀ Γ U P)
    (op : ∀ g, Spin (U g)) (ok : ∀ g, B.legal g (D g)) (t : CutList l₁)
    (a : Tick B D Γ U slots₀ l₁ H r₃ r₄ Δ bottom time g)
    (vacant : ∀ i ∈ (Γ g).zone, ∀ j ∈ (Γ g).zone,
      Spin.physical (form (LinearEquiv.refl _ _)) i j = Spin.physical H i j) :
    Redo r₃ r₄ Δ (bottom g + (Γ g).nodes) (Γ g).zone
      (edge (B.axis g) (D g).pin (B.price g) (D g).pin)
      (edge (B.axis g) (D g).pin B.side (D g).pin)
      (time g) (D g).pin ((U g).trans ((D g).op (B.axis g))) := by
  have l : ClosedCuts e₀ B (Γ g).zone [g].toFinset := by
    rw [z.zone]
    constructor
    · intro k b i m
      simp only [List.toFinset_cons,List.toFinset_nil,insert_empty_eq,mem_singleton] at b
      subst k
      exact m
    intro i m k b
    rw [B.eq b m]
    simp
  exact use_answer a z op ok (by simp) l t (fun z => ⟨z,fun _ => rfl⟩) rfl vacant


def Logged (B : Base V m) (θ : Fin m → Fin m) (π₀ : Fin m → ℤ)
    (Γ : V → Upper (Fin m)) (U : V → Op) (O : V → FamilyOut F (Fin m))
    (κ₀ : Archive F (Fin m)) (start : V → ℕ) (H₀ : Form F (Fin m → F)) :=
  ∀ g, ∃ (r : Bool) (Q : FamilyOut F (Fin m)) (A₀ : Op) (Z : Form F (Fin m → F)) (v : Fin m → F)
      (h : v (B.axis g) = 1),
    Upper.Taped (Probe κ₀ π₀ B.side (Spin.physical H₀)) r (start g) (Γ g) θ π₀ (B.price g) B.side Q A₀ ∧
    Legal (B.price g) B.side Z ∧
    Allowed (B.price g) B.side (B.axis g) v ∧
    Confined (liftAt Z (B.axis g) v h) (Γ g).zone ∧
    U g = A₀.trans (liftAt Z (B.axis g) v h) ∧ O g = installed Q (B.price g) Z (B.axis g) v ∧
    Realizes (stretch (B.price g) (B.axis g) 1) B.side (O g) (stars F (B.axis g) (Γ g).zone)

theorem Saved.operator (z : Saved B θ π₀ Γ U O) (g : V) : Spin (U g) := by
  obtain ⟨r,Q,A₀,Z,v,w,b,leg,a,off,u,y,f⟩ := z.child g
  rw [u]
  exact b.operator.chain (lift_spin _ _ _ _)

theorem sinks (z : Saved B θ π₀ Γ U O) (h : Lineage B D)
    (ok : ∀ g, B.legal g (D g)) (t : CutList l₁)
    (a : ∀ g, Tick B D Γ U slots₀ l₁ H r₃ r₄ Δ bottom time g)
    (vacant : ∀ g, ∀ i ∈ (Γ g).zone, ∀ j ∈ (Γ g).zone,
      Spin.physical (form (LinearEquiv.refl _ _)) i j = Spin.physical H i j)
    (entry : Logged B θ π₀ Γ U O κ₀ start H₀)
    (request : ∀ g k, k < (Γ g).nodes →
      LowerRequest e₀ κ₀ π₀ B.side H₀ r₃ r₄ Δ (start g + k) (bottom g + k)) :
    Sinks (z.storage h) bottom time r₃ r₄ Δ := by
  intro g pos
  obtain ⟨r,Q,A₀,Z,v,w,b,leg,c,off,u,y,f⟩ := entry g
  have child := active_move b (requests (c:=Γ g) (request g))
  have tick := (z.storage h).tick z.operator ok t (a g) (vacant g)
  have held := (h g).proper.held
  rw [← z.zone] at held
  rw [y] at f
  rw [u] at tick ⊢
  refine Booked.cut held z.odd pos child leg c off f ?_ tick
  intro J x y' m _
  unfold offers at m
  rw [y,u] at m
  exact m

end NR53.Wedge.Spin.Deferred.Nested
