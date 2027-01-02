import NR15.Root.MdGather
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open scoped symmDiff
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {n : ℕ}
variable {r₀ : Bool} {g : V}
  {B : Base V n} {D D' : V → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ χ₂ p₂ s₂ : Fin n → ℤ}
  {l : ℤ} {j₀ i₀ : Fin n} {H M N K : Form F (Fin n → F)}
  {Γ : V → Upper (Fin n)} {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {R T : Ext F (Fin n → F) →ₗ[F] F}
  {X Y W : List (Fin n)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F


variable {κ : Archive F (Fin n)} {o : ℕ}


open scoped Classical
variable {slot : V → ℕ} {time : V → ℤ}


variable {μ : Archive F (Fin n)} {j i m : ℕ} {f : ℕ → ℕ}

def HiddenAt (Γ : V → Upper (Fin n)) (slot : V → ℕ) (S : Finset V) (i : ℕ) :=
  ∃ g ∈ S, i ≤ slot g ∧ slot g ≤ i+(Γ g).nodes

def CopyAt (κ μ : Archive F (Fin n)) (i j : ℕ) :=
  ∀ ⦃L π p χ l a v U⦄, κ.Known i L π p χ l a v U → μ.Known j L π p χ l a v U

def Walk (κ μ : Archive F (Fin n)) (Γ : V → Upper (Fin n)) (slot : V → ℕ)
    (S : Finset V) (o m : ℕ) (f : ℕ → ℕ) :=
  ∀ i, o ≤ i → i < o+m →
    (HiddenAt Γ slot S i ∧ f (i+1) = f i) ∨
    (¬ HiddenAt Γ slot S i ∧ f (i+1) = f i + 1 ∧ CopyAt κ μ i (f i))

theorem Gather.hit (w : Gather Γ slot time o c d S₀) (h : HiddenAt Γ slot S₀ i) :
    o ≤ i ∧ i < o+d.nodes := by
  obtain ⟨g,e,u,t⟩ := h
  obtain ⟨x,y,_⟩ := w.every e
  omega

theorem HiddenAt.union : HiddenAt Γ slot (S₀ ∪ S₁) i ↔
    HiddenAt Γ slot S₀ i ∨ HiddenAt Γ slot S₁ i := by
  simp only [HiddenAt,mem_union]
  grind

theorem Walk.children (a : Gather Γ slot time o c d S₀)
    (b : Gather Γ slot time (o+d.nodes) a₁ a₂ S₁)
    (u : Walk κ μ Γ slot (S₀ ∪ S₁) o (d.nodes+a₂.nodes) f) :
    Walk κ μ Γ slot S₀ o d.nodes f ∧ Walk κ μ Γ slot S₁ (o+d.nodes) a₂.nodes f := by
  constructor
  · intro i t r
    have e : ¬HiddenAt Γ slot S₁ i := fun h => (not_le.mpr r) (b.hit h).1
    simpa only [HiddenAt.union,e,or_false] using u i t (by omega)
  intro i t r
  have e : ¬HiddenAt Γ slot S₀ i := fun h => (not_lt.mpr t) (a.hit h).2
  simpa only [HiddenAt.union,e,false_or] using u i (by omega) (by omega)

theorem Walk.last (a : Gather Γ slot time o c d S₀)
    (u : Walk κ μ Γ slot S₀ o (d.nodes+1) f) :
    Walk κ μ Γ slot S₀ o d.nodes f ∧
    f (o+d.nodes+1) = f (o+d.nodes) + 1 ∧ CopyAt κ μ (o+d.nodes) (f (o+d.nodes)) := by
  refine ⟨fun i t r => u i t (by omega),?_⟩
  exact ((u _ (Nat.le_add_right _ _) (by omega)).resolve_left (fun h =>
    (lt_irrefl _) (a.hit h.1).2)).2

theorem Walk.run (u : Walk κ μ Γ slot ∅ o m f) :
    f (o+m) = f o + m ∧ Readdress κ.Known μ.Known o (f o) m := by
  have t (x : ℕ) (h : x < m) :=
    ((u (o+x) (by omega) (by omega)).resolve_left (by simp [HiddenAt])).2
  have y (x : ℕ) (h : x ≤ m) : f (o+x) = f o+x := by
    induction x with
    | zero => simp
    | succ x ih =>
      have w := (t x (by omega)).1
      rw [← Nat.add_assoc,w,ih (by omega),Nat.add_assoc]
  refine ⟨y _ le_rfl,?_⟩
  intro i e L π p χ l a v U _ _ h
  rw [← y i e.le]
  exact (t i e).2 h

theorem Gather.offset (w : Gather Γ slot time o c d S₀)
    (u : Walk κ μ Γ slot S₀ o d.nodes f) :
    f (o+d.nodes) = f o + c.nodes := by
  induction w with
  | plain => exact u.run.1
  | @freeze o g key =>
    have y (x : ℕ) (b : x ≤ (Γ g).nodes+1) : f (o+x) = f o := by
      induction x with
      | zero => simp
      | succ x ih =>
        have h : HiddenAt Γ slot {g} (o+x) :=
          ⟨g,mem_singleton_self _,by omega,by omega⟩
        have t := ((u (o+x) (by omega) (by rw [Upper.nodes];omega)).resolve_right
          (fun z => z.1 h)).2
        exact t.trans (ih (by omega))
    exact y _ le_rfl
  | merge a b _ d e =>
    rw [Upper.nodes] at u
    obtain ⟨v,w⟩ := u.children a b
    rw [Upper.nodes,Upper.nodes,← Nat.add_assoc,e w,d v,Nat.add_assoc]
  | rise _ a h =>
    rw [Upper.nodes] at u
    obtain ⟨v,t,_⟩ := u.last a
    rw [Upper.nodes,Upper.nodes,← Nat.add_assoc,t,h v,Nat.add_assoc]

theorem relocate (v : Spin.Kept κ.Known r₀ o β π τ χ Q A₀)
    (e : Readdress κ.Known μ.Known o i β.nodes) :
    Spin.Kept μ.Known r₀ i β π τ χ Q A₀ := by
  induction v generalizing i with
  | void => exact .void
  | pair a b c => exact .pair a b c
  | merge _ _ d x y => exact .merge (x e.left) (y e.right) d
  | @raise o α π p s Q T l j v pin A old a h w g f c u t l z ih =>
    exact .raise (ih e.left) a h w g f c u t l
      (e α.nodes (Nat.lt_succ_self _) h
        (old.clean.built.confined.thenOp (isolated (h:=pin) h f u)) z)
  | adjust _ t g y => exact .adjust (y e) t g

end NR53.Wedge.Spin.Deferred.Nested
