import NR15.Root.Crate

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

structure Equipment (n h : ℕ) (X D : Finset ℕ) (x : Sheet F)
    (σ : Schema) (pos : Mem ℕ) (s : Intervals) (ids : DNS.Stack)
    (bp : Mem (Blank F)) : Prop where
  issued : Issued X D x
  grades : ∃ v, Grades X σ x.cols v
  stripes : Stripes X D σ s h
  units : PreUnits X D σ x ids bp
  seeds : ∀ i < n, seed pos i = x.link i
  free : x.free ≤ n
  height : n < 2^h

def setFee (h w : ℕ) (σ : Schema) (s : Intervals) (ids : DNS.Stack)
    (bp : Mem (Blank F)) :=
  3+w+ids.1+ (1+2*(h+1))*billRows s (count σ)+feeTable h ids bp ids.1

theorem Equipment.run (t : Equipment n h X D x σ pos s ids bp) :
    ∃ α a c l, (unpack F).Runs (shipment h σ (ceiling X) x.free pos s ids bp) a l ∧
      Active n X D σ h x α a.1 c ∧ a.1.2.2.1 = 0 ∧
      l + charge h c ≤ setFee h x.free σ s ids bp := by
  have g := t.issued.good
  have v := hall_room (D:=D) g pos t.height t.seeds
  have w := t.stripes
  obtain ⟨α,v₀,c,r,y,u,e,p⟩ := w.build (F:=F) le_rfl v
  have l : Layout X D h α σ := by
    refine ⟨w.pos,w.size,w.no,w.row,e.ge,w.seq,?_⟩
    intro j m d i b
    rw [p j m d]
    simp [stripe,b]
  have g' : x.named ⊆ range n :=
    fun i m => mem_range.mpr ((g.1.early i m).trans_le t.free)
  have y' : Room (range n) X D x.live x.link h α v₀ c := by rw [t.issued.live];exact y
  have s₁ : X ⊆ range n := g.1.via.trans g'
  obtain ⟨β,z,k,d,b,f,z₀,t₀,h₀⟩ := t.units.expand l y' s₁ g le_rfl
  rw [show ids.front ids.1 = ids from rfl,t.units.1.1] at t₀
  have q := t₀.bench t.issued t.units.1 (fun i a => t.seeds i (mem_range.mp (g' a)))
    t.grades (l.expand b)
  have dis : Disjoint X D := by
    rw [← t.issued.live]
    exact disjoint_left.mpr fun i a b => (g.1.separate i b).2.2 (g.1.via a)
  refine ⟨_,_,_,_,unpack_run (l:=ceiling X) (n:=x.free) r.run f.run,
    ⟨q,l.expand b,z₀,t.issued.live.subset,dis,g'⟩,rfl,?_⟩
  have q₀ := Nat.mul_le_mul_left (h+1) u
  unfold setFee
  unfold Index.charge at h₀ ⊢
  nlinarith

end NR15.Root.Index
