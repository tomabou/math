import NR15.Root.Dispatcher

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

structure Active (n : ℕ) (X D : Finset ℕ) (σ : Schema) (h : ℕ)
    (x : Sheet F) (α : World) (v : Core F) (c : ℕ) : Prop where
  stock : Stocked X D σ h α x v.1
  frame : Layout X D h α σ
  room : Room (range n) X D x.live x.link h α v.2.1 c
  below : x.live ⊆ D
  disj : Disjoint X D
  names : x.named ⊆ range n

def Orders (i j a b : ℕ) := (a=i ∧ b=j) ∨ (a=j ∧ b=i)
theorem Orders.flip {a b : ℕ} (p : Orders i j a b) : Orders j i a b := p.symm

variable (p₀ : Active n X D σ h x α c₀ c)
include p₀
theorem Active.ask (e : i ∈ x.named) : Index.ask c₀ i = x.link i := by
  rw [Index.ask,p₀.stock.height,p₀.room.1.clan.get (p₀.names e)]

theorem Active.rows : X ⊆ range n := p₀.stock.start.trans p₀.names

theorem Active.sort {a b : ℕ} (g : Appeal X x i j P Q) (o : Orders i j a b)
    (m : DNS.Book) :
    asked c₀ (startCmd a b m) = startAction c₀.1 c₀.2.1 x i j m c₀.2.2 := by
  have e : lower c₀ a b = (i,j) := by
    rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp only [lower,p₀.ask g.src,p₀.ask g.dst,g.order,g.order.not_gt,ite_true,ite_false]
  simp only [asked,startCmd,e,p₀.ask g.src,p₀.ask g.dst]
  rfl

theorem Active.fit (g : Appeal X x i j P Q) (a : Ready X D σ x i)
    (b : Ready X D σ x j) : Fit X D σ h α x c₀.1 i j P Q :=
  ⟨p₀.stock,p₀.frame,g,a,b,p₀.below,p₀.disj⟩

theorem Active.shrink (e : Includes α β) (m : Z ⊆ x.live)
    (r : Room (range n) X D Z x.link h β f b₁) (u : Plot F) :
    Active n X D σ h (x.shrink Z) β (c₀.1,f,u) b₁ :=
  ⟨(p₀.stock.expand e).shrink Z,p₀.frame.expand e,r,m.trans p₀.below,
    p₀.disj,p₀.names⟩

theorem Active.chief (g : Good X x) (m : i ∈ x.lead) : Chief (range n) x.link i :=
  ⟨p₀.names (g.2.leaders_iff.mp m).1,(g.2.leaders_iff.mp m).2⟩

theorem Active.absorb (g : Good X x) (m : i ∈ x.lead) (l : j ∈ x.lead) (w : j < i) :
    Active n X D σ h (x.join i j) α (absorbAt c₀.1 c₀.2.1 c₀.2.2 i j) c := by
  refine ⟨p₀.stock.join g m l w,p₀.frame,?_,p₀.below,p₀.disj,p₀.names⟩
  change Room _ _ _ _ _ _ _ (fuse _ _ _ _) _
  simp only [p₀.stock.height]
  exact p₀.room.fuse (p₀.chief g m) (p₀.chief g l)

end NR15.Root.Index
