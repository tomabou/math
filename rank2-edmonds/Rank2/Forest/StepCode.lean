import Rank2.Forest.ReviseCode

/-! Tabulate x=A*w once, then update both tables. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Frame.Program
open Code Run

abbrev State (I J : Type) := Both (Mat I I) (Mat I J)

structure Input (A : Wire) (I J : Type) where
  left : Bank A I I
  rows : Bank A I J

variable {I J K : Type} [Field K] [DecidableEq K] [Fintype I] [Online.Address I] [Fintype J]
    {A B : Wire} {x : A K} {g : Gauge K} {h : ℕ}
    {W : Matrix I Unit K} {V : Matrix Unit I K} {U : Matrix Unit J K}
    {F : Data I J K} {R : Input A I J}
    {w : Bank A I Unit} {v : Bank A Unit I} {u : Bank A Unit J}

def state (F : Data I J K) : State I J K := (F.left,F.rows)

structure Ready (g : Gauge K) (R : Input A I J) (x : A K) (F : Data I J K)
    (t h : ℕ) : Prop where
  left : Delivers g R.left x F.left t h
  rows : Delivers g R.rows x F.rows t h

def Bounded (g : Gauge K) (h : ℕ) (F : Data I J K) :=
  Small g h F.left ∧ Small g h F.rows

def Input.pull (R : Input A I J) (p : Code B A) : Input B I J :=
  ⟨Bank.pull p R.left,Bank.pull p R.rows⟩

def Input.read (p : Code A (State I J)) : Input A I J :=
  ⟨Code.get (.seq p .fst),Code.get (.seq p .snd)⟩
omit [Online.Address I] [Fintype I] [Fintype J] in
theorem Ready.before {t : ℕ} (hr : Ready g R x F t h) (y : B K) :
    Ready g (R.pull (.fst (B := B))) (x,y) F t h :=
  ⟨hr.left.before y,hr.rows.before y⟩

omit [Online.Address I] [Fintype I] [Fintype J] in
theorem Ready.weaken {t t' h' : ℕ} (hr : Ready g R x F t h) (ht : t ≤ t') (hh : h ≤ h') :
    Ready g R x F t' h' := ⟨hr.left.weaken ht hh,hr.rows.weaken ht hh⟩

omit [Online.Address I] in
theorem saved (hb : Bounded g h F) (x : A K) :
    Ready g (Input.read (Code.snd (A := A) (B := State I J))) (x,state F) F 4 h := by
  have he : Reads g (.seq .snd .fst) ((x,state F) : Both A (State I J) K) F.left 0 h := by
    simp [state,Reads,run,Meets,Run.pure]; rfl
  have hd : Reads g (.seq .snd .snd) ((x,state F) : Both A (State I J) K) F.rows 0 h := by
    simp [state,Reads,run,Meets,Run.pure]; rfl
  exact ⟨Delivers.read he hb.1, Delivers.read hd hb.2⟩

def bothCode (R : Input A I J) (a : Bank A I Unit) (v : Bank A Unit I) (u : Bank A Unit J) :
    Code A (State I J) :=
  .pair (reviseCode a v R.left) (reviseCode a v (Bank.add R.rows (Bank.outer a u)))

def stepCode (R : Input A I J) (w : Bank A I Unit) (v : Bank A Unit I) (u : Bank A Unit J) :
    Code A (State I J) :=
  .keep (matrix (Bank.fixed R.left w))
    (bothCode (R.pull .fst) (Code.get .snd) (Bank.pull .fst v) (Bank.pull .fst u))
def stepW (n k : ℕ) := 5000*(n+1)*(n+k+2)
def prodH (n h : ℕ) := n*(2*h+5)+2
def bothH (n h : ℕ) := prodH n h + 2*h+5
def stepH (n h : ℕ) := reviseH n (bothH n h)

theorem step_meets (L : Labels I J) (hr : Ready g R x F 40 h)
    (hw : Delivers g w x W 40 h) (hv : Delivers g v x V 40 h) (hu : Delivers g u x U 40 h) :
    Meets ((stepCode R w v u).run (height g) x) (state (step L F W V U))
      (stepW (Fintype.card I) (Fintype.card J)) (stepH (Fintype.card I) h) ∧
    Bounded g (stepH (Fintype.card I) h) (step L F W V U) := by
  let n := Fintype.card I
  let y : Mat I Unit K := F.left * W
  have ht := hr.left.fixed hw
  rw [show h+h+2+3 = 2*h+5 by omega] at ht
  have ha := Delivers.saved ht.small x
  let b := bothH n h
  have hb : h ≤ b := by unfold b bothH; omega
  have hc : n*(2*h+5)+2 ≤ b := by unfold b bothH prodH; omega
  have ha' := ha.weaken (show 4 ≤ 256 by decide) hc
  have hv' := (hv.before y).weaken (show 40 ≤ 256 by decide) hb
  have hr' := (hr.left.before y).weaken (show 40 ≤ 256 by decide) hb
  have hu' := (hr.rows.before y).add (ha.outer (hu.before y))
  have hz := hu'.weaken (show 40+(4+(40+1)+1) ≤ 256 by decide)
    (show h+(n*(2*h+5)+2+h+2)+3 ≤ b by unfold b bothH prodH; omega)
  obtain ⟨hl,hl'⟩ := revise_meets ha' hv' hr'
  obtain ⟨hd,hd'⟩ := revise_meets ha' hv' hz
  have he := keep_meets ht.pack (pair_meets hl hd)
  refine ⟨he.weaken ?_ ?_,hl',hd'⟩
  · simp only [Fintype.card_unit,matCost,stepW,reviseW]
    ring_nf
    omega
  · unfold stepH b bothH prodH reviseH
    unfold n at *
    omega

end Rank2.Forest.Frame.Program
