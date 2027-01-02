import NR15.Root.KeyGrid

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

variable {s : Intervals}

open DNS.RangeCheck
variable {ids : DNS.Stack} {bp : Mem (Blank F)}

variable {units₀ : Installed F} {pos : Mem ℕ}

variable (b₉ : Equipment n h X D x σ pos s ids bp)
    (a₀'₀ : Axes X D σ x bp)

include b₉ a₀'₀

theorem Equipment.axis (m : i ∈ x.named) (l : i < ceiling X)
    (q : k ∈ normal X) :
    gridLines σ ids (ceiling X) bp x.free pos i (axisKey σ k) = x.cols i k := by
  have g := b₉.issued.good
  have v := g.1.early i m
  have s₀ := g.2.self_mem m
  have p := (g.all i).trans_lt l
  have r : x.link i ∈ DNS.RangeCheck.support (ids.front ids.1) := by
    rw [show ids.front ids.1 = ids from rfl,b₉.units.1.1]
    exact s₀
  rw [gridLines,tab_in _ _ v,b₉.seeds _ (v.trans_le b₉.free),keyGrid_in b₉.units.1 p le_rfl r,
    ← b₉.issued.copies _ m]
  obtain ⟨z,t⟩ := b₉.units.2 _ s₀
  rcases mem_insert.mp q with rfl|y
  · rw [key_zero];exact z.base
  obtain ⟨a,b⟩ := a₀'₀.active _ s₀ p
  have u : get σ (bp (x.link i)).2 k = x.cols (x.link i) k := by
    rw [← a];exact z.get false _ y
  rw [key_read (fun e => b₉.stripes.no false (e ▸ y)) (a₀'₀.extent k y) b,u]
  rw [u,t]
  exact a₀'₀.color _ s₀ p _ y

theorem Equipment.window (t : Stocked X D σ h α x r₀) :
    Loom.Windowed X x (keysAt σ x.free r₀) (gridLines σ ids (ceiling X) bp x.free pos) := by
  have w : ceiling X ≤ width σ := by
    have d : X.sup id ≤ width σ - 1 :=
      Finset.sup_le fun i m => Nat.le_sub_one_of_lt (a₀'₀.extent i m)
    unfold ceiling;have := b₉.stripes.pos;omega
  constructor
  intro i m c
  have p := (t.data i m (t.first i m (c.trans_le w))).2
  obtain ⟨u,z⟩ := p.sample (b₉.issued.good.1.normal _ m)
  refine ⟨_,u,z,fun j l e => ?_⟩
  rw [keysAt,tab_in _ _ (b₉.issued.good.1.early i m)]
  exact b₉.axis a₀'₀ l e u

end NR15.Root.Index
