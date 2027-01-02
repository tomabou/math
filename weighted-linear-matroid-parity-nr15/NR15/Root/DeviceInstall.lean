import NR15.Root.OpenPage
import NR15.Root.DeviceDiff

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

abbrev Depot (F : Type) := Schema × Mem F

def has (x : (Bool × Depot F) × ℕ) :=
  rows x.1.2.1 x.1.1 x.2 && decide (x.1.2.2 x.2 ≠ 0)

def active (σ : Schema) (m : Mem F) (X : Finset ℕ) :=
  X.filter fun i => i < width σ ∧ m i ≠ 0

abbrev Send (F : Type) := Schema × Vault × Device F

def install (F : Type) [Field F] [DecidableEq F] : Job F (Send F) Vault :=
  Job.toggle (fun x => ink x.2.2) (by circuit)
    ((Job.step (fun x => (((x.1,table x.2.2),0,width x.1),x.2.1)) (by circuit)).seq
      (print (has (F:=F)) (by circuit)))
    (Job.step (fun x => x.2.1) (by circuit))

variable (t : Layout X D h α σ)
include t

theorem Layout.install (q : Room N X D Z u h α f c) (a : site y = f.2.1) :
    ∃ β g b, Includes α β ∧ (Index.install F).Runs (σ,f,y) g (depth σ (ink y)+1) ∧
      Room N X D Z u h β g b ∧ Private X D β σ y ∧
      b ≤ c + (if ink y then 2*width σ else 0) := by
  by_cases e : ink y = true
  · have v : ∀ d, origin (active σ (table y) X) (active σ (table y) D) d =
        active σ (table y) (origin X D d) := by intro d; cases d <;> rfl
    have s : 0 + width σ < 2^h := by simpa using t.height
    have r := q.print (k:=0) (n:=width σ) (F:=F) (test:=has) (p:=by circuit) (σ,table y)
      (show active σ (table y) X ⊆ X from filter_subset ..)
      (show active σ (table y) D ⊆ D from filter_subset ..)
    have w (d : Bool) : (∀ i ∈ active σ (table y) (origin X D d),
        0 ≤ i ∧ i < 0 + width σ) ∧
        (∀ i, 0 ≤ i → i < 0 + width σ → (has ((d,(σ,table y)),i) = true ↔
          i ∈ active σ (table y) (origin X D d))) ∧
          0 ∉ active σ (table y) (origin X D d) := by
      refine ⟨fun i m => ⟨Nat.zero_le _,by simpa using (mem_filter.mp m).2.1⟩,?_,
        fun z => t.no _ (mem_filter.mp z).1⟩
      intro i _ l
      have l' : i < width σ := by simpa using l
      simp [active,has,t.row _ _ l',l']
    obtain ⟨g,p,z⟩ := r (by intro d; rw [v]; exact w d) s
    rw [depth,ite_eq_left e]
    refine ⟨_,g,_,Includes.more ..,Job.branch_true e ⟨_,⟨rfl,Nat.succ_pos _⟩,p⟩,z,?_,?_⟩
    · intro _
      rw [a,q.2.size]
      refine ⟨Nat.lt_succ_self _,?_⟩
      intro d i l
      cases d <;> simp [sites,origin,World.expand,active,l]
    have b (S : Finset ℕ) : (active σ (table y) S).card ≤ width σ :=
      (card_le_card (show active σ (table y) S ⊆ range (width σ) from
        fun _ m => mem_range.mpr (mem_filter.mp m).2.1)).trans_eq (card_range _)
    rw [ite_eq_left e]
    have bx := b X
    have := b D
    omega
  exact ⟨α,f,c,.refl _,Job.branch_false (Bool.eq_false_iff.mpr e) ⟨rfl,Nat.succ_pos _⟩,
    q,fun z => False.elim (e z),Nat.le_add_right ..⟩

end NR15.Root.Index
