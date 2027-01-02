import NR15.Root.MdPush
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



variable {cards : V → Ticket F n} {a₀ : Ticket F n}
variable {O : V → FamilyOut F (Fin n)}


variable {μ : Archive F (Fin n)} {f : ℕ → ℕ} {i : ℕ}


theorem relocate_upper (v : Upper.Kept κ.Known r₀ o c θ π τ χ Q A₀)
    (e : Readdress κ.Known μ.Known o i c.nodes) :
    Upper.Kept μ.Known r₀ i c θ π τ χ Q A₀ := by
  induction v generalizing i with
  | real h => exact .real (relocate h e)
  | cut a b c d f => exact .cut a b c d f
  | merge _ _ d x y => exact .merge (x e.left) (y e.right) d
  | @raise o α θ π p s Q T l j v pin A old a h w g f c u t l z ih =>
    exact .raise (ih e.left) a h w g f c u t l
      (e α.nodes (Nat.lt_succ_self _) h
        (old.clean.build.confined.thenOp (isolated (h:=pin) h f u)) z)
  | adjust _ t g y => exact .adjust (y e) t g

variable {C : Matrix (Fin n) (Fin n) F}

theorem Locked.before (a : Locked κ θ π χ Γ slot time cards o c d S₀ τ Q A₀)
    (f : ∀ i, χ i % 2 = 1) : Upper.Kept κ.Known true o d θ π τ χ Q A₀ := by
  induction a with
  | plain h => exact .real h
  | freeze g _ b e => exact .adjust b.kept f (fun i h => ⟨rfl,(e i h).symm,rfl,rfl⟩)
  | merge _ _ _ w u v => exact .merge u v w
  | rise _ a b c d h k l y t e q r =>
    exact .adjust (.raise r a b c d h k l (fun _ => y) t e) f
      (fun i z => ⟨rfl,(q i z).symm,rfl,rfl⟩)

theorem Locked.fits (a : Locked κ θ π χ Γ slot time cards o c d S₀ τ Q A₀)
    (f : ∀ i, χ i % 2 = 1) (m : FitsInside d.full A₀ C)
    (q : g ∈ S₀) :
    FitsInside (.stretchBy (time g) (Γ g).full) (cards g).operator C := by
  induction a with
  | plain => simp at q
  | freeze g _ b e =>
    obtain rfl := mem_singleton.mp q
    exact m
  | merge p b w x u v =>
    obtain ⟨hl,hr⟩ := m.join (p.before f).clean.build.confined (b.before f).clean.build.confined x
    exact (mem_union.mp q).elim (u hl) (v hr)
  | rise t _ _ _ _ _ h _ _ _ _ _ u =>
    exact u (Upper.Build.down m (t.before f).clean.build h) q

theorem Lock.relocate (a : Lock κ o c θ π χ l a₀)
    (e : Readdress κ.Known μ.Known o i (c.nodes+1)) :
    Lock μ i c θ π χ l a₀ := by
  obtain ⟨P,G,A,x,h,u,pos,pin,al,leg,off,cross,sm,half,all,t,v,g⟩ := a
  refine ⟨P,G,A,x,h,relocate_upper u e.left,pos,pin,al,leg,off,cross,sm,half,all,?_,v,g⟩
  exact e c.nodes (Nat.lt_succ_self _) pin
    (u.clean.build.confined.thenOp (isolated (h:=h) pin off sm)) t

def Cold (κ μ : Archive F (Fin n)) (Γ : V → Upper (Fin n)) (slot : V → ℕ)
    (S : Finset V) (o m : ℕ) (f : ℕ → ℕ) :=
  ∀ i, o ≤ i → i < o+m →
    (¬ HiddenAt Γ slot S i ∧ f (i+1) = f i) ∨
    (HiddenAt Γ slot S i ∧ f (i+1) = f i + 1 ∧ CopyAt κ μ i (f i))

theorem Cold.children (a : Gather Γ slot time o c d S₀)
    (b : Gather Γ slot time (o+d.nodes) a₁ a₂ S₁)
    (u : Cold κ μ Γ slot (S₀ ∪ S₁) o (d.nodes+a₂.nodes) f) :
    Cold κ μ Γ slot S₀ o d.nodes f ∧ Cold κ μ Γ slot S₁ (o+d.nodes) a₂.nodes f := by
  constructor
  · intro i t r
    have e : ¬HiddenAt Γ slot S₁ i := fun h => (not_le.mpr r) (b.hit h).1
    simpa only [HiddenAt.union,e,or_false] using u i t (by omega)
  intro i t r
  have e : ¬HiddenAt Γ slot S₀ i := fun h => (not_lt.mpr t) (a.hit h).2
  simpa only [HiddenAt.union,e,false_or] using u i (by omega) (by omega)


theorem Cold.before (a : Gather Γ slot time o c d S₀)
    (u : Cold κ μ Γ slot S₀ o (d.nodes+1) f) :
    Cold κ μ Γ slot S₀ o d.nodes f ∧ f (o+d.nodes+1) = f (o+d.nodes) := by
  refine ⟨fun i t r => u i t (by omega),?_⟩
  exact ((u _ (Nat.le_add_right _ _) (by omega)).resolve_right (fun h =>
    (lt_irrefl _) (a.hit h.1).2)).2

theorem Cold.inert {m : ℕ} (u : Cold κ μ Γ slot ∅ o m f) :
    f (o+m) = f o := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← Nat.add_assoc]
    exact (((u _ (Nat.le_add_right _ _) (by omega)).resolve_right (fun h => by
      simpa [HiddenAt] using h.1)).2).trans (ih (fun i t e => u i t (by omega)))

theorem Cold.whole (k : slot g = o + (Γ g).nodes)
    (u : Cold κ μ Γ slot {g} o ((Γ g).nodes+1) f) :
    f (o+((Γ g).nodes+1)) = f o + ((Γ g).nodes+1) ∧
    Readdress κ.Known μ.Known o (f o) ((Γ g).nodes+1) := by
  have h (j : ℕ) (t : j ≤ (Γ g).nodes) :=
    ((u (o+j) (Nat.le_add_right _ _) (by omega)).resolve_left (fun v =>
      v.1 ⟨g,mem_singleton_self _,by omega,by omega⟩)).2
  have z (j : ℕ) (t : j ≤ (Γ g).nodes+1) : f (o+j) = f o+j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [← Nat.add_assoc,(h j (by omega)).1,ih (by omega),Nat.add_assoc]
  refine ⟨z _ le_rfl,?_⟩
  intro j t L π p s l x v G _ _ a
  rw [← z _ (le_of_lt t)]
  exact (h j (by omega)).2 a

end NR53.Wedge.Spin.Deferred.Nested
