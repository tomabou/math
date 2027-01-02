import NR15.Root.DeviceInfo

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

abbrev Ask (F : Type) := (ℕ × Bool × ℕ × ℕ) × Schema × Vault × Device F
def target (x : Ask F) : RequestData F :=
  ((x.1.1,x.1.2.1,x.1.2.2.1,min x.1.2.2.2 (cut x.2.2.2)),
    x.2.2.1,sectors x.2.1 x.2.2.2)

def query (F : Type) [Field F] [DecidableEq F] : Job F (Ask F) (Vault × ℕ) :=
  (Job.step target (by circuit)).seq (collect F)

def support (X D Z : Finset ℕ) (u : ℕ → ℕ) (d : Bool) (p : ℕ) (a : Col F) :=
  (origin X D d).filter fun i => available Z u d p i ∧ a i ≠ 0

def rate (h : ℕ) (σ : Schema) := (h+1)*(2*count σ+3)
def charge (h : ℕ) (c : ℕ) := (h+1)*c

theorem Last.view (q : Image X D α σ a₀ y) (t : Layout X D h α σ)
    (e : Last ((coverage (sites α δ) (sectors σ y) (sectors σ y).1).filter
      (available Z u δ p)) (min n (cut y)) i) : Last (support X D Z u δ p a₀) n i := by
  constructor
  · intro v
    obtain ⟨m,l⟩ := e.found v
    obtain ⟨a,d⟩ := mem_filter.mp m
    obtain ⟨r,s⟩ := (t.detail q.ready q.cut _ _).mpr ⟨a,lt_of_lt_of_le l (min_le_right ..)⟩
    rw [q.applies _ _ r] at s
    exact ⟨mem_filter.mpr ⟨r,d,s⟩,l.trans_le (min_le_left ..)⟩
  intro j m l
  obtain ⟨r,d,s⟩ := mem_filter.mp m
  rw [← q.applies _ _ r] at s
  obtain ⟨a,b⟩ := (t.detail q.ready q.cut _ _).mp ⟨r,s⟩
  exact e.later _ (mem_filter.mpr ⟨a,d⟩) (lt_min l b)

theorem Room.query (r : Room N X D Z u h α f c) (e : X ⊆ N)
    (q : Image X D α σ a₀ y) (t : Layout X D h α σ) (d : Bool) (p n : ℕ) :
    ∃ g i k b, (Index.query F).Runs ((h,d,p,n),σ,f,y) (g,i) k ∧
      Room N X D Z u h α g b ∧ Last (support X D Z u d p a₀) n i ∧
      k + charge h b ≤ rate h σ + charge h c := by
  obtain ⟨g,i,k,b,u',r',l,m⟩ := r.lookup e (t.valid q.ready) d p (min n (cut y))
  refine ⟨g,i,k,b,⟨_,⟨rfl,(collect F).pos u'⟩,u'⟩,r',l.view q t,?_⟩
  exact m.trans (by unfold charge rate; nlinarith [sectors_count y σ])

def contacts (X : Finset ℕ) (a : Col F) := X.filter (fun i => a i ≠ 0)

theorem support_normal (X D Z : Finset ℕ) (u : ℕ → ℕ) (p : ℕ) (a : Col F) :
    support X D Z u false p a =
      contacts X (DP.skip (X.filter fun i => u i = p) a) := by
  ext i
  simp only [support,origin,available,contacts,mem_filter,DP.skip,ite_false,Bool.false_eq_true]
  split_ifs <;> grind

theorem support_live (r : Z ⊆ D) (X : Finset ℕ) (u : ℕ → ℕ) (p : ℕ) (a : Col F) :
    support X D Z u true p a = contacts Z a := by
  ext i
  simp only [support,origin,available,contacts,mem_filter,ite_true]
  exact ⟨fun h => h.2,fun h => ⟨r h.1,h⟩⟩

end NR15.Root.Index
