import NR15.Flag.LoomSparse
import NR15.Flag.PanelShift

/-! Each ordinary arm uses a stable numerical name until it is
retired or rewritten. The stage data name one source per target.
No side condition on the range of addresses is required. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Static
open NR53 NR15.Run Finset Dyad
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p a b o w h r : ℕ}
    {δ : ℝ} {ι D : Type*} {T : ι → ℝ}


abbrev Stage (F : Type) := Mem (Loom.Op F) × Grid F
abbrev Book (F : Type) := (Life × Mem Ids) × Ids × Mem (Stage F)
abbrev Page (F : Type) := Book F × Span

def depth (x : Book F) := x.1.1.1
def listAt (x : Book F) (t : ℕ) := x.1.2 t
def probes (x : Book F) := x.2.1
def record (x : Book F) (t : ℕ) := x.2.2 t
def choice (x : Book F) (t i : ℕ) := (record x t).1 i
def live (x : Book F) (i : ℕ) := alive x.1.1 i
def liveSpan (x : Book F) (i o w : ℕ) := ∀ t < w, live x i (o+t)
def kept (x : Book F) (i w k : ℕ) := Chosen (live x i) w k
def step (x : Book F) (t i j : ℕ) :=
  (choice x t i).2 * (record x t).2 j (choice x t i).1

def menu (z : Page F) : Menu := (z.1.1.1,z.2,listAt z.1 (z.2.1*z.2.2))
def targets (z : Page F) := pick (menu z)
def count (x : Book F) (w k : ℕ) := (targets (x,w,k)).1

def point (z : Page F) (t : ℕ) := z.2.1*z.2.2+t
def panel (z : Page F) (y : Ids) : Loom.Board F :=
  ((y.1,(probes z.1).1,z.2.1),
    tab (fun _ => (0,0)) z.2.1 (fun t => tab (0,0) y.1
      fun i => choice z.1 (point z t) (y.2 i)),
    tab (fun _ _ => 0) z.2.1 (fun t => (record z.1 (point z t)).2),
    (probes z.1).2)
def input (z : Page F) := panel z (targets z)

def original (x : Book F) (t : ℕ) : Loom.Board F :=
  (((listAt x t).1,0,1), (fun _ i => choice x t ((listAt x t).2 i)),
    (fun _ _ _ => 0),id)
def mass (x : Book F) (t : ℕ) := #(Loom.edges (original x t) 0)

variable {x : Book F} {z : Page F}

theorem listed (u : i < (targets z).1) :
    kept z.1 ((targets z).2 i) z.2.1 z.2.2 := (true_at u).2

theorem surviving (u : kept x i w k) : liveSpan x i (w*k) w := by
  intro t e
  exact u.1 _ ⟨Nat.le_add_right _ _,by rw [Nat.mul_succ]; omega⟩

theorem port (u : t < z.2.1) (v : i < (targets z).1) :
    Loom.op (input z) t i = choice z.1 (point z t) ((targets z).2 i) := by
  rw [Loom.op,input,panel]
  dsimp only
  rw [tab_in _ _ u,tab_in _ _ v]

theorem value (u : t < z.2.1) (v : i < (targets z).1) :
    Loom.value (input z) t i j =
      step z.1 (point z t) ((targets z).2 i) ((probes z.1).2 j) := by
  rw [Loom.value,port u v]
  simp only [input,panel,tab_in _ _ u]
  rfl

end NR15.Flag.Static
