import NR15.Root.Prime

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

abbrev Blank (F : Type) := Schema × Device F
abbrev Launch (F : Type) := (ℕ × Blank F) × Vault
abbrev Here (F : Type) := Vault × Device F × ℕ

def readyAt (x : Device F) (j : ℕ) : Device F := device (ink x) j (cut x) (base x) (table x)
def placed (x : Launch F) := readyAt x.1.2.2 x.2.2.1

def light (F : Type) [Field F] [DecidableEq F] : Job F (Launch F) (Here F) :=
  ((install F).along (fun x => (x.1.2.1,x.2,placed x)) (by circuit)).seq <|
    ((query F).along (fun z =>
      ((z.1.1.1,false,width z.1.1.2.1,width z.1.1.2.1),z.1.1.2.1,z.2,placed z.1))
        (by circuit)).seq (Job.step (fun r => (r.2.1,placed r.1.1,r.2.2)) (by circuit))

structure Staged (X D : Finset ℕ) (σ : Schema) (a : Col F) (z : Blank F) : Prop where
  crop : Crop σ z.1
  tail : ink z.2 = true → ∀ i, width z.1 ≤ i → table z.2 i = 0
  cut : Index.cut z.2 ≤ width z.1
  base : Index.base z.2 = a 0
  get : ∀ d i, i ∈ origin X D d → Index.get z.1 z.2 i = a i

def lightFee (h : ℕ) (z : Blank F) := rate h z.1 + 4*(h+1)*(depth z.1 (ink z.2) + 1)

variable {z₁ : Blank F}

theorem Staged.wide (p : Staged X D σ a₀ z₁) (i : ℕ)
    (q : Private X D α σ (readyAt z₁.2 i)) :
    Image X D α σ a₀ (readyAt z₁.2 i) := by
  refine ⟨p.cut.trans p.crop.width,q,p.base,fun d j m => ?_⟩
  rw [←p.get d j m]
  change Index.get σ z₁.2 j = Index.get z₁.1 z₁.2 j
  unfold Index.get
  by_cases e : j < Index.cut z₁.2
  · rw [p.crop.core (e.trans_le p.cut)]
  simp [e]

theorem open_one (l : Layout X D h α σ) (b : Room N X D x.live x.link h α f c)
    (s : X ⊆ N) (g : Good X x)
    (a : Staged X D σ a₀ z₁) :
    ∃ β r t n, Includes α β ∧ (light F).Runs ((h,z₁),f) r n ∧
      Room N X D x.live x.link h β r.1 t ∧ Image X D β σ a₀ r.2.1 ∧
      Parent X a₀ r.2.2 ∧ ink r.2.1 = ink z₁.2 ∧
      n + charge h t ≤ lightFee h z₁ + charge h c := by
  let y := readyAt z₁.2 f.2.1
  have v := a.crop.layout l
  obtain ⟨β,w,d,u,r,e,p,b'⟩ :=
    v.prime (y:=y) b rfl a.tail
  have im : Image X D β z₁.1 a₀ y := ⟨a.cut,p _,a.base,a.get⟩
  obtain ⟨w',j,k,t,fq,cq,m,kb⟩ := e.parent s g (v.expand u) im
  refine ⟨_,(w',y,j),t,depth z₁.1 (ink y)+1+k,u,
    ⟨(((h,z₁),f),w),⟨rfl,Job.mono _ r (by omega)⟩,
    ((((h,z₁),f),w),w',j),⟨rfl,Job.mono _ fq (by omega)⟩,
    rfl,by omega⟩,cq,a.wide _ (p _),m,rfl,?_⟩
  change depth z₁.1 (ink y)+1+k + charge h t ≤
    rate h z₁.1 + 4*(h+1)*(depth z₁.1 (ink y)+1) + charge h c
  have l : d ≤ c+2*depth z₁.1 (ink y) := by
    unfold depth
    split_ifs at b' ⊢ <;> omega
  unfold charge at kb ⊢
  nlinarith [Nat.mul_le_mul_left (h+1) l]

end NR15.Root.Index
