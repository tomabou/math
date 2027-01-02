import NR15.Root.Banks

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Index
open NR53 NR15.DP NR15.Run Finset Flag.Symbol

variable {F : Type} [Field F] [DecidableEq F] {M N X Y D S T V : Finset ℕ}
  {i j k l n p q h : ℕ} {u v w : ℕ → ℕ} {a b d : Clan}

variable {g : Door} {W : Window}

variable {A B : Sites} {book : Book} {c : ℕ} {x : Page}

variable {s : Sector F}

variable {α β γ : World} {Z Z' : Finset ℕ} {r : Bag} {o : Info} {f : Vault}

abbrev RequestData (F : Type) := (ℕ × Bool × ℕ × ℕ) × Vault × Sector F
def rotate (x : RequestData F) : (Rotate F × ℕ) × Book × ℕ :=
  let t := x.1.2.1
  let f := x.2.1
  let p := x.2.2
  ((args x.1.1 (t,f.1) p (if t then 0 else x.1.2.2.1) x.1.2.2.2,p.1),
    (if t then f.2.2.2 else f.2.2.1),0)

def insertBook (x : RequestData F × Book × ℕ) : Vault × ℕ :=
  let f := x.1.2.1
  let p := if x.1.1.2.1 then (f.2.2.1,x.2.1) else (x.2.1,f.2.2.2)
  ((f.1,f.2.1,p),x.2.2)

def collect (F : Type) [Field F] [DecidableEq F] : Job F (RequestData F) (Vault × ℕ) :=
  (((issue F).cycle.along rotate (by circuit))).seq (Job.step insertBook (by circuit))

def sites (α : World) (b : Bool) := if b then α.dedicated else α.actual
def available (Z : Finset ℕ) (u : ℕ → ℕ) (b : Bool) (p i : ℕ) :=
  if b then i ∈ Z else u i ≠ p
instance (Z : Finset ℕ) (u : ℕ → ℕ) (b : Bool) (p i : ℕ) :
    Decidable (available Z u b p i) := by unfold available; infer_instance

variable (q₀ : Room N X D Z u h α f c)
include q₀

theorem Room.lookup (r : X ⊆ N) (a : Valid (range α.size) s)
    (d : Bool) (p n : ℕ) :
    ∃ y j t b, (collect F).Runs ((h,d,p,n),f,s) (y,j) t ∧
      Room N X D Z u h α y b ∧
      Last ((coverage (sites α d) s s.1).filter (available Z u d p)) n j ∧
      t + (h+1)*b ≤ (h+1)*(c+2*s.1+1) := by
  obtain ⟨k,l,e,m,w⟩ := q₀.2.caps
  cases d
  · have S : ∀ i ∈ range α.size, Shows (α.actual i) h (false,f.1) u :=
      fun i v j t => q₀.1.clan.get (r ((q₀.2.inside i (mem_range.mp v)).1 t))
    obtain ⟨y,j,t,b,g,a',w',d⟩ := m.lookup a S p n
    refine ⟨_,j,t,b+l,⟨(_,y,j),⟨rfl,g⟩,⟨rfl,((Index.issue F).cycle.pos g)⟩⟩,
      ⟨q₀.1,q₀.2.size,q₀.2.inside,b,l,rfl,a',w⟩,?_,?_⟩
    · unfold available; simpa [available,sites] using w'
    rw [e]; nlinarith
  have S : ∀ i ∈ range α.size, Shows (α.dedicated i) h (true,f.1) (living Z) := by
    intro i v j t
    have u := q₀.1.mask _ ((q₀.2.inside i (mem_range.mp v)).2 t)
    simp [stamp,living,u,ite_not]
  obtain ⟨y,j,t,b,g,a',w',d⟩ := w.lookup a S 0 n
  refine ⟨_,j,t,k+b,⟨(_,y,j),⟨rfl,g⟩,⟨rfl,((Index.issue F).cycle.pos g)⟩⟩,
    ⟨q₀.1,q₀.2.size,q₀.2.inside,k,b,rfl,m,a'⟩,?_,?_⟩
  · have f : ∀ i, living Z i ≠ 0 ↔ i ∈ Z := by simp [living]
    unfold available; simpa [available,sites,f] using w'
  rw [e]; nlinarith

end NR15.Root.Index
