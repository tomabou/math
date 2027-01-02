import NR15.Root.Solo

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

abbrev Interval := ℕ × ℕ
abbrev Receipt := (Interval × Interval) × ℕ × Bool
abbrev File := Session × Mem (ℕ × ℕ)
abbrev Archive (F : Type) := Core F × Mem Receipt
abbrev Data (F : Type) := (File × ℕ) × Archive F

def report (x : Data F) : Contest F := (x.1.1.1,x.1.1.2 x.1.2,x.2.1)
def atTick (x : Core F) := (free x.1,x.2.2.1)
def due (x : Core F) (i t : ℕ) (d : Bool) :=
  2*minorAt x.1 d + if ink (units x.1 (leader t x.2.1.1.1 i)) = d then 0 else 1
def file (x : Contest F) (y : Core F) : Receipt :=
  let a := x.2.2
  let i := x.2.1.1
  let j := x.2.1.2
  let d := ink (units a.1 j)
  let t := height a.1
  ((atTick a,atTick y),ask a i,(!x.1.2 j) && decide (due y i t d < due a i t d))

def save (x : Data F × Core F) : Archive F :=
  (x.2,store x.1.2.2 x.1.1.2 (file (report x.1) x.2))
def issueHeight (x : Data F × Core F) := height x.1.2.1.1
set_option maxHeartbeats 1500000 in
theorem save_fast : Quick F issueHeight (save (F:=F)) := by
  unfold save file due ask leader root; quick

def round (F : Type) [Field F] [DecidableEq F] : Job.Body F File (Archive F) :=
  ((compete F).along report (by circuit)).seq (Job.fast issueHeight save save_fast)

def entry (X : Finset ℕ) (x x₁ : Sheet F) (i j b l : ℕ) (y : Receipt) :=
  y.1 = ((x.free,b),(x₁.free,b+l)) ∧
  (i ∈ x.named → y.2.1 = x.link i ∧
    (j ∈ x.named → y.2.2 = Sheet.odd X x x₁ i j) ∧
    (j ∈ x.live → y.2.2 = false))

theorem Active.due (p : Active n X D σ h x α c₀ c) (g : Good X x)
    (m : i ∈ x.named) (d : Bool) : Index.due c₀ i h d = fund X x i d := by
  rw [Index.due,p.stock.minor,p.room.1.clan.get (p.names m),
    p.stock.color _ (g.2.mem _ m)]
  rfl

theorem file_ok (p : Active n X D σ h x α c₀ c) (p' : Active n X D σ h x₁ β c₁ b₁)
    (g : Good X x) (a : Feed X D x i j x₁ L) (q : Shown D x mask)
    (u : More c₀.2.2 c₁.2.2 (raises {i} L)) :
    entry X x x₁ i j c₀.2.2.1 L.length (file (vs n mask i j c₀) c₁) := by
  refine ⟨by simp [file,vs,atTick,p.stock.free,p'.stock.free,u.length],fun m =>
    ⟨p.ask m,fun y => ?_,fun y => ?_⟩⟩
  · simp only [file,vs,p.stock.height,p.stock.color _ y,
      p.due g m,p'.due a.good (a.ext.sub m),q.clear _ y]
    simp [Sheet.odd]
  simp [file,vs,q.dark _ (p.below y)]

end NR15.Root.Index
