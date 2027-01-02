import NR15.Root.LedgerSend

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Ledger
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Hall
variable {I F : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {P V R : Finset ℕ} {A C : Columns F} {a b c d : Col F}
    {v : ℕ → I → F} {Y : ℕ → Finset I} {t : Bool → I}
    {S T U Q X Z : Finset I} {i j k : ℕ} {l m r : I} {α β : Bool}
    {x y z g f : I → F} {h : I → I} {ρ : I → ℕ}
    {L M N : Flag.Sequence I F} {u : Flag.Note I F}

variable {o : Role I F} {e : ℕ → Role I F}
open Role

variable {E J D H : Finset ℕ}

variable {k₀ d₀ : I → I} {S₀ T₀ U₀ X₀ Y₀ : Finset I}


open Hall Vault
variable {id : I → ℕ} {α₀ : Mem ℕ} {s q : Stack} {z₀ : Vault.Product F}
    {d₁ : Mem F} {φ : Fin s.1 ≃ ↥Q} {n n₀ n₁ : ℕ}
variable {u₁ : Sheet F} {D₂ : ℕ → Finset I} {f₁ : ℕ → I → F}

/-- One selected transit or source stores its arms, local owner map,
and physical probe values. A source repeats its only axis. -/
abbrev Ink (F : Type) := Stack × Mem ℕ × Mem F

def front (a : Ink F) (i : ℕ) := a.1.2 i
def back (a : Ink F) (i : ℕ) := a.2.1 (front a i)
def covers (a : Ink F) (j : ℕ) := ∃ i < a.1.1, j = front a i ∨ j = back a i

structure Patch (id : I → ℕ) (X : Finset I) (f : I → F) (a : Ink F) (n : ℕ) : Prop where
  fits : a.1.1 ≤ n
  labels : ∀ j, covers a j ↔ ∃ x ∈ X, id x = j
  read : ∀ x ∈ X, a.2.2 (id x) = f x

def leaf (F : Type) [Field F] (i j : ℕ) : Ink F :=
  ((1,fun _ => i),fun _ => j,fun k => if k = i then 1 else 0)

theorem covers_leaf (F : Type) [Field F] :
    covers (leaf F i j) k ↔ k = i ∨ k = j := by simp [covers,front,back,leaf]

theorem source (f : I → ℕ) (x : I) (p : 0 < n) :
    Patch f {x} (axis F x) (leaf F (f x) (f x)) n :=
  ⟨p,fun _ => by rw [covers_leaf]; simp [eq_comm],
    fun _ m => by rw [mem_singleton.mp m]; simp [leaf,axis]⟩

theorem second (y : id l ≠ id m) (p : 0 < n) :
    Patch id {l,m} (axis F m) (leaf F (id m) (id l)) n := by
  refine ⟨p,?_,?_⟩
  · intro j; rw [covers_leaf]
    simp [eq_comm,or_comm]
  intro i b
  simp only [mem_insert,mem_singleton] at b
  rcases b with rfl|rfl
  · have : i ≠ m := fun q => y (congrArg id q)
    simp [leaf,axis,y,this]
  simp [leaf,axis]

theorem chosen_tip (q : Path.Choice h _root_.id X) (u : l ∈ X) :
    ∃ i ∈ Wires.touched h X, l = i ∨ l = h i := by
  obtain ⟨i,t,n,z⟩ := q _ u
  exact ⟨i,mem_filter.mpr ⟨(z i t).mpr (.inr rfl),by rw [t]; exact n.symm⟩,
    by rw [t]; exact ((z l rfl).mp u).symm⟩

theorem first (d : Path.Choice h _root_.id X) (u : ∀ i ∈ X, h (h i) = h i)
    (s₀ : Stack.Lists s ((Wires.touched h X).image id))
    (t : s.1 ≤ n)
    (p : ∀ i ∈ X, α₀ (id i) = id (h i))
    (m : ∀ i ∈ X, d₁ (id i) = f i) :
    Patch id X f (s,α₀,d₁) n := by
  refine ⟨t,?_,m⟩
  intro j
  constructor
  · rintro ⟨i,y,rfl|rfl⟩
    · exact (mem_image.mp (s₀.get y)).imp (fun _ q => ⟨(mem_filter.mp q.1).1,q.2⟩)
    obtain ⟨l,a,c⟩ := mem_image.mp (s₀.get y)
    have g := (mem_filter.mp a).1
    obtain ⟨k,_,_,z⟩ := d _ g
    exact ⟨h l,(z _ (u _ g)).mpr (.inl rfl),(p _ g).symm.trans (congrArg α₀ c)⟩
  rintro ⟨l,h,rfl⟩
  obtain ⟨i,b,r⟩ := chosen_tip d h
  obtain ⟨k,o,y⟩ := s₀.exists (mem_image_of_mem id b)
  refine ⟨k,o,?_⟩
  rcases r with rfl|rfl
  · exact .inl y.symm
  right
  exact ((p _ (mem_filter.mp b).1).symm.trans (congrArg α₀ y.symm))

end NR15.Root.Ledger
