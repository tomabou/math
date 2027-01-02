import NR15.Root.BookFactory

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

variable {σ : Schema} {y y₁ y₂ : Device F} {a₀ b₀ : Col F} {ρ : F} {δ : Bool}

def place (f : Vault) (x y : Page) : Vault :=
  (f.1,f.2.1+1,store f.2.2.1 f.2.1 x,store f.2.2.2 f.2.1 y)

theorem Room.place (a : Room N X D Z u h α f c) (l : S ⊆ X) (r : T ⊆ D)
    {x y : Page} (p : Survey S h u x S.card) (q : Survey T h (living Z) y T.card) :
    Room N X D Z u h (α.expand S T) (place f x y) (c + S.card + T.card) := by
  obtain ⟨i,j,b,s,t⟩ := a.2.caps
  have z : α.size ∉ range α.size := notMem_range_self
  have v := s.add z p
  have w := t.add z q
  rw [← range_add_one] at v w
  refine ⟨a.1,congrArg (· + 1) a.2.size,?_,i+S.card,j+T.card,by omega,?_,?_⟩
  · intro k m
    change k < α.size+1 at m
    by_cases e : k = α.size
    · subst k
      simpa [World.expand] using And.intro l r
    simpa [World.expand,store,e] using a.2.inside k (by omega)
  · simpa only [Index.place,World.expand,a.2.size] using v
  simpa only [Index.place,World.expand,a.2.size] using w

variable {P : Type}

abbrev Print (P : Type) := (P × ℕ × ℕ) × Vault

def print (test : (Bool × P) × ℕ → Bool) (p : Fixed F test) :
    Job F (Print P) Vault :=
  ((factory test p).along (fun r => ((false,r.1.1),r.1.2)) (by circuit)).seq <|
    ((factory test p).along (fun r => ((true,r.1.1.1),r.1.1.2)) (by circuit)).seq
      (Job.step (fun r => place r.1.1.2 r.1.2 r.2) (by circuit))

theorem Room.print {test : (Bool × P) × ℕ → Bool} {p : Fixed F test}
    (g : Room N X D Z u h α f c) (x : P) (l : S ⊆ X) (r : T ⊆ D)
    (w : ∀ b, (∀ i ∈ origin S T b, k ≤ i ∧ i < k+n) ∧
      (∀ i, k ≤ i → i < k+n → (test ((b,x),i) = true ↔ i ∈ origin S T b)) ∧
      0 ∉ origin S T b)
    (e : k+n < 2^h) :
    ∃ f', (Index.print test p).Runs ((x,k,n),f) f' (n+1) ∧
      Room N X D Z u h (α.expand S T) f' (c + S.card + T.card) := by
  obtain ⟨a,u',v⟩ := construct (p:=p) (false,x) (w false).1 (w false).2.1 (w false).2.2 e u
  obtain ⟨b,s,t⟩ := construct (p:=p) (true,x) (w true).1 (w true).2.1 (w true).2.2 e (living Z)
  exact ⟨Index.place f a b,⟨(_,a),⟨rfl,u'⟩,(_,b),⟨rfl,s⟩,⟨rfl,Nat.succ_pos _⟩⟩,g.place l r v t⟩

end NR15.Root.Index
