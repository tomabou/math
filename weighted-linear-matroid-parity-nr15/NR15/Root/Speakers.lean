import NR15.Root.RecordChoices

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Index
open NR53 NR15.DP NR15.Run Finset Flag.Symbol

variable {F : Type} [Field F] [DecidableEq F] {M N X Y D S T V : Finset ℕ}
  {i j k l n p q h : ℕ} {u v w : ℕ → ℕ} {a b d : Clan}

variable {g : Door} {W : Window}

variable  {book : Book} {c : ℕ} 


variable {α β γ : World} {Z Z' : Finset ℕ} {r : Bag} {o : Info} {f : Vault}

variable {σ : Schema} {y y₁ y₂ : Device F} {a₀ b₀ : Col F} {ρ : F} {δ : Bool}

variable {A : Columns F} {links : Mem ℕ} {mark : DNS.Book} {P Q : Finset ℕ}

open Flag.Symbol.Sheet
variable {x x₀ x₁ x₂ : Sheet F} {L M₀ H₀ : Log F} {t : Tag F} {e : Hint F}

variable {r₀ r₁ r₂ : Stock F}

variable {z : Twins F} {pred : ℕ → Prop} {out : ℕ → Finset ℕ}

variable {voice : Voice F} {u₀ u₁ u₂ : Plot F}

def voices (r : Stock F) (i j : ℕ) (d : ToneData F) (b : Books) : Voice F :=
  ((straight d,units r i,units r j,subtractor d),b)
def pair (r : Stock F) (i j : ℕ) (d : ToneData F) : Twins F :=
  if quietMode d then (d.1.2,tail (units r i) (units r j) (subtractor d))
  else (units r i,units r j)
def speaker (r : Stock F) (i j : ℕ) (d : ToneData F) (b : Books) : Alarm F :=
  ring (height r) (chart r) (quietMode d) (splitAt d)
    (pair r i j d) (voices r i j d b)

structure Plays (X D : Finset ℕ) (σ : Schema) (h : ℕ) (α : World)
    (a : Alarm F) (p : ℕ → Prop) (out : ℕ → Finset ℕ)
    (Z S : Finset ℕ) : Prop where
  match_ : ∃ δ k z, Search X D σ h α z δ k Z p ∧ a.1 = ((h,σ,δ,k),z)
  sound : Alert a Z p out S

theorem Plays.execute {a : Alarm F} (w : Plays X D σ h α a pred out Z S)
    (r : X ⊆ N) (q : Room N X D Z u h α f c) (s : Sweep F pred out Z Z' L)
    (u₀ : Plot F) (v : Z.card ≤ n) :
    ∃ g u₁ m b, (alarm F).Runs ((a,(f,u₀),true),n+1) (g,u₁) m ∧
      More u₀ u₁ (raises S L) ∧ Room N X D Z' u h α g b ∧
      m + charge h b ≤ 3 * rate h σ * (L.length + 1) + charge h c := by
  obtain ⟨δ,k,z,t,e⟩ := w.match_
  have y : a = ring h σ δ k z a.2 := Prod.ext e rfl
  have u := w.sound
  rw [y] at u ⊢
  exact sweep t r q u s u₀ v

abbrev LiveSet (X : Finset ℕ) (x : Sheet F) (i j k : ℕ) (y : Device F) (l : ℕ)
    (r : Stock F) (mark : DNS.Book) (b : Books) (h : ℕ) (σ : Schema) :=
  (readBoth F).Runs (supports (proto X x i j k y l) r (x.link j) mark) b (rate h σ)

def hears (X : Finset ℕ) (x : Sheet F) (i j k : ℕ) (y : Device F) (l : ℕ)
    (r : Stock F) (b : Books) :=
  speaker r (x.link i) (x.link j) (proto X x i j k y l) b

variable {P₁ P₂ : Finset ℕ} {b₁ : Books}

variable (j₀ : Judgment X D σ h α x r₀ i j P Q k y l)
include j₀

theorem Judgment.lo_peak (e : lo x j k ≠ 0) :
    linksOf r₀ (x.link j) = k := by
  have q := j₀.peak
  exact (Parent.unique (a₀:=lo x j)
    (j₀.start.stock.data _ j₀.start.appeal.early j₀.start.right.2).2
    ⟨fun m => ⟨(mem_insert.mp q.row).resolve_left m,e⟩,
      fun _ m l => (q.ends _ (mem_insert_of_mem m) l).2⟩)


end NR15.Root.Index
