import NR15.Root.Coverage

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

/-- Each site holds one window per kind of row. -/
structure World where
  size : ℕ
  actual : Sites
  dedicated : Sites

def Includes (a b : World) :=
  a.size ≤ b.size ∧ (∀ i < a.size, a.actual i = b.actual i) ∧
    ∀ i < a.size, a.dedicated i = b.dedicated i

def World.expand (a : World) (S T : Finset ℕ) : World :=
  ⟨a.size+1,store a.actual a.size S,store a.dedicated a.size T⟩

variable {α β γ : World} {Z Z' : Finset ℕ}

theorem Includes.refl (a : World) : Includes a a :=
  ⟨le_rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem Includes.more (a : World) (S T : Finset ℕ) : Includes a (a.expand S T) :=
  ⟨Nat.le_succ _,fun _ m => (ite_eq_right m.ne).symm,
    fun _ m => (ite_eq_right m.ne).symm⟩

theorem Includes.trans (a : Includes α β) (b : Includes β γ) : Includes α γ :=
  ⟨a.1.trans b.1,fun _ m => (a.2.1 _ m).trans (b.2.1 _ (m.trans_le a.1)),
    fun _ m => (a.2.2 _ m).trans (b.2.2 _ (m.trans_le a.1))⟩

def living (Z : Finset ℕ) (i : ℕ) := if i ∈ Z then i+1 else 0

abbrev Bag := ℕ × Book × Book
abbrev Info := Clan × Mem Bool
abbrev Vault := Info × Bag

structure Banks (X D Z : Finset ℕ) (u : ℕ → ℕ) (h : ℕ) (α : World) (s : Bag) (c : ℕ) : Prop where
  size : s.1 = α.size
  inside : ∀ i < α.size, α.actual i ⊆ X ∧ α.dedicated i ⊆ D
  caps : ∃ p q, c = p+q ∧ Catalog (range α.size) α.actual h u s.2.1 p ∧
    Catalog (range α.size) α.dedicated h (living Z) s.2.2 q

variable {r : Bag} {o : Info} {f : Vault}
structure Chart (N D Z : Finset ℕ) (u : ℕ → ℕ) (h : ℕ) (o : Info) : Prop where
  clan : Family N h u o.1
  mask : ∀ i ∈ D, o.2 i = true ↔ i ∉ Z

def Room (N X D Z : Finset ℕ) (u : ℕ → ℕ) (h : ℕ) (α : World) (f : Vault) (c : ℕ) :=
  Chart N D Z u h f.1 ∧ Banks X D Z u h α f.2 c

theorem Banks.extend (q : Banks X D Z u h α r c)
    (e : ∀ i j, u i = u j → v i = v j) (t : Z' ⊆ Z) :
    Banks X D Z' v h α r c := by
  obtain ⟨p,k,a,s,w⟩ := q.caps
  refine ⟨q.size,q.inside,p,k,a,s.extend (fun _ _ i _ j _ => e i j),w.extend ?_⟩
  intro _ _ i _ j _ r
  unfold living at r ⊢
  split_ifs <;> grind

theorem Chart.kill (q : Chart N D Z u h o) (i : ℕ) :
    Chart N D (Z.erase i) u h (o.1,store o.2 i true) := by
  refine ⟨q.clan,fun j m => ?_⟩
  simp only [store,mem_erase]
  split <;> simp_all [q.mask _ m]

def kill (f : Vault) (i : ℕ) : Vault := ((f.1.1,store f.1.2 i true),f.2)
def fuse (h : ℕ) (f : Vault) (i j : ℕ) : Vault := ((combine h f.1.1 i j,f.1.2),f.2)

theorem Room.kill (q : Room N X D Z u h α f c) (i : ℕ) :
    Room N X D (Z.erase i) u h α (kill f i) c :=
  ⟨q.1.kill i,q.2.extend (fun _ _ => id) (erase_subset ..)⟩

theorem Room.fuse (q : Room N X D Z u h α f c) (m : Chief N u i) (t : Chief N u j) :
    Room N X D Z (absorb u i j) h α (fuse h f i j) c :=
  ⟨⟨q.1.clan.combine m t,q.1.mask⟩,
    q.2.extend (fun k l e => by unfold absorb; rw [e]) (Subset.refl _)⟩

end NR15.Root.Index
