import NR15.Flag.MoorBase
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Station.Menu
open NR53 NR15.Run NR15.Root.DNS NR15.Flag.Numerical Finset Module
open NR15.Flag.Ordered Bundle Crossing Weave Sluice
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ}
    {i j k l n m o p t r h K L u M : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}
    {s : Fin N → ℤ} {uid : Fin N → ℕ}
    {c back : Bool}

variable {A : ℕ → Node F N} {D : ℕ → Stroke F N}
    {B C : Node F N} {e : Stroke F N} 
    {x : Lace.Source F} {z : Script F} {W : Mem (Page F)}


variable {d : Issue F} {a b : Mix.Shelf} {G : Grid F}
    {Q : Mix.Reg F N} {U : Set ℕ}
local notation "cut₀" => (Prod.fst (Prod.fst d))
local notation "start₀" => (Prod.fst (Prod.snd cut₀))
local notation "len₀" => (Prod.snd (Prod.snd cut₀))
local notation "table₀" => (Prod.fst cut₀)
local notation "test₀" => (((deck d,a),b),G)
local notation "public₀" => (Mix.call test₀ c)
local notation "chart₀" => (Node.chart ∘ A)
local notation "list₀" => (Node.list ∘ A)
local notation "arms₀" => (Node.arms ∘ A)
local notation "base₀" => (Node.base ∘ A)
local notation "open₀" => (Stroke.start ∘ D)
local notation "pin₀" => (Stroke.pivot ∘ D)
local notation "data₀" => (Stroke.entry ∘ D)
local notation "tape₀" => (Lace.events data₀)
local notation "fill₀" => (Beam.fill open₀ (Node.chart (A n)) n)
local notation "height₀" => (Prod.fst (Prod.snd d))
local notation "last₀" => (start₀ + len₀)
local notation "cols₀" => (Prod.fst (Mix.get a (!c)))


namespace Moor
variable {P R H V : Mix.Reg F N} {B₀ : Mix.Form F N}
    {α β : ℕ} {i₁ : Fin N} {v₀ : Fin N → F}
    {j₁ : Mem Bundle.Packet}

def Active (B : Mix.Form F N) (P Q : Mix.Reg F N) (G : Grid F) :=
  Mix.Covers B P (Q ⊔ P) G

theorem Active.subset {P₀ : Mix.Reg F N}
    (g : Active B₀ P Q G) (l : P₀ ≤ P) : Active B₀ P₀ Q G :=
  g.cut l (sup_le_sup le_rfl l)

theorem front (h : d.2.2.1 = false) : firstAt d = start₀ := by
  rw [firstAt,h]; rfl

theorem rear (h : d.2.2.1 = false) : lastAt d = last₀ := by
  rw [lastAt,h]; rfl

theorem passed
    (f : File s uid n A D Q U d)
    (y : Terms n A D d a b α β u L K)
    (dir : d.2.2.1 = false) (atEnd : last₀ = n)
    (future : Mix.Indexed a P) (post : Mix.Indexed b (current s uid A n))
    (l : incoming s uid A D start₀ n ≤ H)
    (q₀ : Q ≤ H)
    (off : Mix.Away P b)
    (g : Active B₀ (H ⊔ P) (current s uid A start₀) G) :
    Active B₀ P (current s uid A n) (once (d,(a,b),G)) := by
  have h₀ : start₀ ≤ n := (Nat.le_add_right _ _).trans f.range
  have o₀ : registry s uid n A D (firstAt d) ≤
      current s uid A start₀ ⊔ (H ⊔ P) := by
    rw [front dir]
    exact (before f.valid h₀).trans (sup_le_sup le_rfl (l.trans le_sup_left))
  have r₀ : current s uid A n ≤ registry s uid n A D (lastAt d) := by
    rw [rear dir,atEnd]
    exact included f.valid le_rfl
  have m : Mix.Covers B₀ P (current s uid A start₀ ⊔ (H ⊔ P)) G :=
    g.cut le_sup_right le_rfl
  have t : Mix.Covers B₀ P P G := m.cut le_rfl (le_sup_right.trans le_sup_right)
  exact (f.single y future post o₀ (q₀.trans (le_sup_left.trans le_sup_right)) r₀ m).add_right
    (t.right_quiet off)

theorem indexed (f : File s uid n A D Q U d)
    (h : Mix.Same a (Mix.Pack.shelf (n,list₀))) :
    Mix.Indexed (Mix.union d.1.2 a) (current s uid A n) := by
  apply (h.add d.1.2).indexed
  refine Mix.owners_indexed f.rows ?_ f.valid.stay (f.valid.flags true)
    (f.valid.flags false) le_rfl
  intro i e j _ r
  exact f.addresses.physical j (r.symm ▸ f.addresses.live le_rfl e)

theorem atStart (s : Fin N → ℤ) (uid : Fin N → ℕ) (A : ℕ → Node F N) :
    current s uid A 0 ≤ direct s uid (A 0).chart (A 0) := by
  rintro c i v (l|⟨u,rfl⟩)
  · exact .inl l
  rw [saved_zero] at u
  have m : Weave.Last (Node.list ∘ A) c 0 0 i := .inl ⟨rfl,u⟩
  have h : ∃ k, Weave.Last (Node.list ∘ A) c 0 k i := ⟨0,m⟩
  have e : h.choose = 0 := h.choose_spec.elim (fun q => q.1) (fun q =>
    (Nat.not_lt_zero _ q.1).elim)
  refine .inr ⟨u,?_⟩
  rw [Weave.archive,dite_eq_left h,e]
  rfl

end Moor
end NR15.Flag.Aux.Station.Menu

