import NR15.Root.TailLast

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

abbrev Tracker (F : Type) := (ℕ × Schema × Bool × ℕ) × Twins F
def chase (x : Tracker F) (f : Vault) (y : Device F) : Ask F :=
  ((x.1.1,true,0,width x.1.2.1),x.1.2.1,f,y)
def meet (x : ((Tracker F × Vault) × Vault × ℕ) × Vault × ℕ) :=
  let t := x.1.1.1
  (x.2.1,endRow t.1.2.2.1 t.1.2.2.2 (cut t.2.1) x.1.2.2 x.2.2)

def probe (F : Type) [Field F] [DecidableEq F] : Job F (Tracker F × Vault) (Vault × ℕ) :=
  ((query F).along (fun x => chase x.1 x.2 x.1.2.1) (by circuit)).seq <|
    ((query F).along (fun x => chase x.1.1 x.2.1 x.1.1.2.2) (by circuit)).seq <|
      Job.step meet (by circuit)

def Fresh (X D : Finset ℕ) (α : World) (σ : Schema) (y : Device F) :=
  Private X D α σ y ∧ cut y ≤ width σ

theorem Image.fresh (p : Image X D α σ a₀ y) : Fresh X D α σ y := ⟨p.ready,p.cut⟩

structure Search (X D : Finset ℕ) (σ : Schema) (h : ℕ) (α : World)
    (z : Twins F) (δ : Bool) (k : ℕ) (Z : Finset ℕ) (p : ℕ → Prop) : Prop where
  frame : Layout X D h α σ
  fst : Fresh X D α σ z.1
  snd : Fresh X D α σ z.2
  live : Z ⊆ D
  hit : ∀ i ∈ Z, foundAt σ z δ k i ↔ p i

theorem Search.restrict (p : Search X D σ h α z δ k Z pred)
    (q : Z' ⊆ Z) : Search X D σ h α z δ k Z' pred :=
  {p with live := q.trans p.live,hit := fun _ m => p.hit _ (q m)}

theorem Search.probe (p : Search X D σ h α z δ k Z pred)
    (q : Room N X D Z u h α f c) (r : X ⊆ N) :
    ∃ g i t b, (Index.probe F).Runs (((h,σ,δ,k),z),f) (g,i) t ∧
      Room N X D Z u h α g b ∧ Latest Z pred i ∧
      t + charge h b ≤ 2 * rate h σ + charge h c := by
  have a := self_image p.fst.1 p.fst.2
  have b := self_image p.snd.1 p.snd.2
  obtain ⟨g,i,l,d,m,v,s,e⟩ := q.query r a p.frame true 0 (width σ)
  obtain ⟨g',j,l',d',m',v',s',e'⟩ := v.query r b p.frame true 0 (width σ)
  rw [support_live p.live] at s s'
  have w := endRow_ok (z:=z) (latest i s (a.hot p.frame).live p.live)
    (latest j s' (b.hot p.frame).live p.live) (fun m => p.frame.no true (p.live m)) δ k
  refine ⟨g',_,l+l',d',⟨(_,g,i),⟨rfl,(query F).mono m (by omega)⟩,
    (_,g',j),⟨rfl,(query F).mono m' (by omega)⟩,⟨rfl,by have := (query F).pos m; omega⟩⟩,
    v',⟨?_,?_⟩,by omega⟩
  · intro n
    obtain ⟨d,l⟩ := w.chosen n
    exact ⟨d,(p.hit _ d).mp l⟩
  intro i d s
  exact fun h => w.missing _ d s ((p.hit _ d).mpr h)

end NR15.Root.Index
