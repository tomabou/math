import Rank2.Internal.PeelLink
import Rank2.Internal.PeelLabel

/-!
# Preparing a walk search

Store the walk, row orientations and numerical coefficients in a common
packed address space. Constructing the endpoint and coefficient arrays,
the matching and the walk is charged once per search.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Chase.Paid
open History Internal Peel Peel.Machine
variable {m n k w h h' : ℕ} {K : Type} [Field K] [DecidableEq K]
  {l : Log m K} {g : Gauge K} {W : Wire} {x₀ : W K}
  {raw : Code W (Flat.Weights m)} {val : Line m → Code W Scalar}
  {v : Line m → K} {e : Line m}

abbrev Meta (m : ℕ) := Both (Report (2*m)) (Arrows (2*m))
abbrev Cash (m : ℕ) := Table (Fin (2*m)) Scalar
abbrev Store (m : ℕ) := Both (Meta m) (Cash m)
abbrev Bench (W : Wire) (m : ℕ) := Both W (Store m)

def stamps (u : Cover m) (e : Line m) : Meta m K :=
  (emit (path u e),(graph u).left)

def cash (l : Log m K) : Cash m K := fun i => l.raw ((encode m).symm i)

def store (l : Log m K) (e : Line m) : Store m K := (stamps l.page e,cash l)

def bench (x₀ : W K) (l : Log m K) (e : Line m) : Bench W m K := (x₀,store l e)

def make (f : Peel.Map n) : Code W (Arrows n) := .tab (fun i => .addr (f i))

theorem make_ok (g : Gauge K) (x₀ : W K) (f : Peel.Map n) :
    Cost g (make f) x₀ f (3*n) 0 := by
  simpa only [make,Fintype.card_fin,mul_comm] using
    (Cost.table (fun i => Cost.addr g x₀ (f i)))

def build (u : Cover m) (e : Line m) : Code W (Meta m) :=
  let a := make (W:=W) (graph u).left
  let z := encode m e
  .pair (.seq (.pair a (make (graph u).right)) (route (seed z) z)) a

theorem build_ok (hl : l.Sound g h) (x₀ : W K) (e : Line m) :
    Cost g (build l.page e) x₀ (stamps l.page e) (2667*(2*m)+5) 0 := by
  have ha := make_ok g x₀ (graph l.page).left
  have hb := make_ok g x₀ (graph l.page).right
  have hc := route_ok g (feasible hl) (seed (encode m e)) (encode m e)
  rw [←assignment_eq] at hc
  exact (((ha.pair hb).seq hc).pair ha).weaken (by omega) le_rfl

def load (raw : Code W (Flat.Weights m)) (u : Cover m) (e : Line m) : Code W (Store m) :=
  .pair (build u e) (.tab fun i => .atIdx raw ((encode m).symm i))

def loadW (m : ℕ) := 5342*m+5

theorem load_ok (hl : l.Sound g h') (hr : Cost g raw x₀ l.raw 0 h) (e : Line m) :
    Cost g (load raw l.page e) x₀ (store l e) (loadW m) h := by
  have ht := Cost.table (fun i => hr.get ((encode m).symm i))
  rw [Fintype.card_fin] at ht
  exact ((build_ok hl x₀ e).pair ht).weaken (by unfold loadW;omega) (by omega)

def headers : Code (Bench W m) (Meta m) := .seq .snd .fst
def weights : Code (Bench W m) (Cash m) := .seq .snd .snd

theorem headers_ok (g : Gauge K) (x₀ : W K) (l : Log m K) (e : Line m) :
    Cost g headers (bench x₀ l e) (stamps l.page e) 0 0 :=
  ⟨⟨rfl,le_rfl,le_rfl⟩,report_low _ _,fun _ => trivial⟩

theorem weights_ok (hr : Cost g raw x₀ l.raw 0 h) (e : Line m) :
    Cost g weights (bench x₀ l e) (cash l) 0 h :=
  ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,fun i => hr.low ((encode m).symm i)⟩

end Rank2.Local.Chase.Paid
