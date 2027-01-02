import NR15.Flag.PanelSort
import NR15.Flag.DyadPay

/-! One append or one retirement batch. Each copy carries a persistent
integer name throughout its ordinary part. A probe is also identified by a
persistent name. Temporary wire addresses can be local to a single stage. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Journal
open NR53 NR15.Run Roster Finset Lane Dyad
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p a b o w h : ℕ}
    {δ : ℝ} {ι D : Type*} {T : ι → ℝ}
    {S : Finset D}

abbrev Book (F : Type) :=
  (Life × Mem Ids) × (Ids × ℕ × ℕ) × Mem (Lane.Stage F)
abbrev Page (F : Type) := Book F × Span

def depth (x : Book F) := x.1.1.1
def listAt (x : Book F) (t : ℕ) := x.1.2 t
def probes (x : Book F) := x.2.1.1
def allowance (x : Book F) := x.2.1.2.1
def exponent (x : Book F) := x.2.1.2.2
def record (x : Book F) (t : ℕ) := x.2.2 t
def key (x : Book F) (t i : ℕ) := (record x t).2.1 i
def wage (x : Book F) (t i : ℕ) := Roster.rate (record x t).1.1 (key x t i)
def live (x : Book F) (i : ℕ) := alive x.1.1 i
def liveSpan (x : Book F) (i o w : ℕ) := ∀ t < w, live x i (o+t)
def kept (x : Book F) (i w k : ℕ) := Chosen (live x i) w k
def step (x : Book F) (t i j : ℕ) :=
  Lane.delta (record x t).1 (exponent x) 0 (key x t i)
    ((record x t).2.2.1 j) ((record x t).2.2.2 j)

def menu (z : Page F) : Menu := (z.1.1.1,z.2,listAt z.1 (z.2.1*z.2.2))
def targets (z : Page F) := pick (menu z)
def times (s : Span) : Ids := (s.1,tab 0 s.1 (fun t => s.1*s.2 + t))
def tray (z : Page F) : Tray F :=
  ((targets z,probes z.1,times z.2),(0,1,allowance z.1),z.1.2.2)
def input (z : Page F) := Replay.prepare (tray z)

variable {x : Book F} {z : Page F}

theorem listed (u : i < (targets z).1) :
    kept z.1 ((targets z).2 i) z.2.1 z.2.2 := (true_at u).2

theorem surviving (u : kept x i w k) : liveSpan x i (w*k) w := by
  intro t e
  exact u.1 _ ⟨Nat.le_add_right _ _,by rw [Nat.mul_succ]; omega⟩

theorem recorded (u : t < w) : stage (tray (x,w,k)) t = record x (w*k+t) :=
  congrArg x.2.2 (tab_in _ _ u)

theorem aimed (u : t < w) :
    arm (tray (x,w,k)) t i = key x (w*k+t) ((targets (x,w,k)).2 i) := by
  rw [arm,recorded u]; rfl

theorem wageAt (u : t < w) : Replay.amountAt (tray (x,w,k)) t i =
    wage x (w*k+t) ((targets (x,w,k)).2 i) := by
  rw [Replay.amountAt,recorded u,aimed u]; rfl

theorem change (u : t < w) :
    Replay.delta (input (x,w,k)) (exponent x) i j t =
      step x (w*k+t) ((targets (x,w,k)).2 i) ((probes x).2 j) := by
  change Lane.delta (stage (tray (x,w,k)) t).1 (exponent x) t
      (arm (tray (x,w,k)) t i) (values (tray (x,w,k)) t j)
      (pivots (tray (x,w,k)) t j) = _
  rw [values,pivots,recorded u,aimed u]
  simp only [step,Lane.delta,collect,by_order,by_price,by_pivot]
  rfl

end NR15.Flag.Journal
