import NR15.Root.KeyTrace
import NR15.Root.ReadAxes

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

variable {c₀ c₁ c₂ : Core F} {b₉' b₁ b₂ : ℕ}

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

local notation "crate" => shipment h σ (ceiling X) x.free pos s ids bp
variable (b₉ : Equipment n h X D x σ pos s ids bp)
    (a₀'₀ : Axes X D σ x bp)

abbrev Arrive (F : Type) := (Crate F × Archive F) × Grid F

def mailKeys (z : Crate F × Archive F) :=
  ((z.1,z.1.2.2.1.1),fun _ _ : ℕ => (0:F))

def finalCost (z : Arrive F) := z.1.1.1.2.1

def readyData (z : Arrive F) :=
  let c := z.1.1
  let u := c.1.1.2.2
  let n := finalCost z
  (z.1.2,keysAt u n z.1.2.1.1,tab (fun _ => 0) n (fun i => z.2 (seed c.1.2.2 i)))

theorem ready_quick : Quick F finalCost (readyData (F:=F)) := by
  let r := Fixed.var (F:=F) (X:=Arrive F)
  have c := show Fixed F (finalCost (F:=F)) by circuit
  have p := tabQuick c (show Fixed F (fun _ : Arrive F => (0:ℕ)) by circuit)
    (show Fixed F (fun z : Arrive F × ℕ =>
      axisKey z.1.1.1.1.1.2.2 (linksOf z.1.1.2.1.1 z.2)) by circuit)
  have g := tabQuick c (show Fixed F (fun _ : Arrive F => fun _ : ℕ => (0:F)) by circuit)
    (show Fixed F (fun z : Arrive F × ℕ => z.1.2 (seed z.1.1.1.1.2.2 z.2)) by circuit)
  exact (Quick.fixed _ r.fst.snd).pair (p.pair g)

def stage (F : Type) [Field F] [DecidableEq F] :
    Job F (Crate F) (Archive F × Mem ℕ × Grid F) :=
  ((unpack F).along (fun x => x) (by circuit)).seq <|
    ((keyJob F).cycle.along mailKeys (by circuit)).seq <|
    Job.fast finalCost readyData ready_quick

def prepareFee (h w : ℕ) (σ : Schema) (s : Intervals) (ids : DNS.Stack) (bp : Mem (Blank F)) :=
  setFee h w σ s ids bp + 2 + feeTable h ids bp ids.1 + w

include b₉ a₀'₀
theorem Equipment.prepare :
    ∃ α a r L c l, (Index.stage F).Runs crate (a,r,L) l ∧ Active n X D σ h x α a.1 c ∧
      a.1.2.2.1 = 0 ∧ Loom.Windowed X x r L ∧
      l + charge h c ≤ prepareFee h x.free σ s ids bp := by
  obtain ⟨α,a,c,l,q,t,d,v⟩ := b₉.run
  have g := (b₉.keyTrace a₀'₀ le_rfl).run
  let L := keyGrid σ ids (ceiling X) bp ids.1
  refine ⟨_,_,_,_,_,l+2+feeTable h ids bp ids.1+x.free,
    ⟨(crate,a),⟨rfl,Job.mono _ q (by omega)⟩,
      ((crate,a),L),⟨rfl,Job.mono _ g (by omega)⟩,rfl,?_⟩,
      t,d,b₉.window a₀'₀ t.stock,?_⟩
  · change x.free+1 ≤ _;omega
  unfold prepareFee;omega

end NR15.Root.Index
