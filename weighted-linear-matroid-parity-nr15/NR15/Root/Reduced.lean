import NR15.Root.Refocus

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

variable {stack : Stack} {cmd : Op}

variable {c₀ c₁ c₂ : Core F} {b₀' b₁ b₂ : ℕ}

variable {a₁ a₂ m m₁ m₂ d₀ d₁ d₂ b₃ : ℕ} {book₀ book₁ : DNS.Book} {u₃ : Plot F}

variable {mask : Mem Bool} {v₀ : ℕ}

open NR15.Root.Flag
variable {J J₁ J₂ : Net.Plan}

variable {a₀' a₁' a₂' : Archive F} {history : Mem Receipt} {order : Mem (ℕ × ℕ)}

variable {τ : Schema}

theorem Stocked.focus (s : Stocked X D σ h α x r₀) (g : Good X x)
    (w : Crop σ τ)
    (p : ∀ i ∈ x.named, i < width τ → Hot X D τ (x.cols i))
    (q : ∃ v, Grades X τ x.cols v) :
    Stocked X D τ h α x (cropStock r₀ τ) := by
  refine ⟨?_,s.free,s.minor,s.start,p,fun i m => ?_,s.tags,fun i m l => ?_,q⟩
  · exact congrArg (fun e : Profile => (e.1,e.2.1,τ)) s.profile
  · rw [crop_unit s g m]; exact s.color _ m
  rw [crop_unit s g m]
  obtain ⟨a,b⟩ := s.data i m (w.hot l)
  exact ⟨w.image a l,b⟩

structure Reduced (X D : Finset ℕ) (τ : Schema) (x : Sheet F) : Prop where
  first : ∀ i ∈ x.named, i < width τ → Hot X D τ (x.cols i)
  grades : ∃ v, Grades X τ x.cols v
  low : width τ ≤ x.free

theorem Reduced.after (p : Reduced X D τ x) (g : Good X x)
    (z : Grows X x x₁) : Reduced X D τ x₁ := by
  obtain ⟨u,v⟩ := p.grades
  refine ⟨fun i m w => ?_,⟨u,v.cap,fun i m w j a b => ?_⟩,p.low.trans z.ext.later⟩
  · have x := ((z.count _).mp m).resolve_right (fun y => (w.trans_le p.low).not_ge y.1)
    rw [z.ext.values _ x]
    exact p.first _ x w
  rw [z.ext.values _ (g.1.via m)] at b
  exact v.dag i m w j a b

theorem Active.focus (a : Active n X D σ h x α a₀'.1 c)
    (w : Crop σ τ) (p : Reduced X D τ x) (g : Good X x) :
    Active n X D τ h x α (cropArchive (a₀',τ)).1 c ∧
    (refocus F).Runs (a₀',τ) (cropArchive (a₀',τ)) (x.free+1) :=
  ⟨⟨a.stock.focus g w p.first p.grades,w.layout a.frame,a.room,a.below,a.disj,a.names⟩,
   rfl,Nat.add_le_add_right a.stock.free.le _⟩

end NR15.Root.Index
