import Rank2.OnlineAssets.Stock
import Rank2.OnlineLocal.Contract
import Rank2.OnlineLocal.ToolsPlan

/-!
Interfaces *after* compilation. Each of the maps into these records will
be closed by a specific compiler. None of the following records is part
of the input format of the final compiler. Thus their procedure fields are
generated, not parameters of the resulting theorem.
-/
set_option autoImplicit false
namespace Rank2.Device
open Online Forest.Epoch
variable {X : Type}

structure Resources where
  f : Guard Rates
  l : ℕ
  c : ℕ
  t : ℕ
  a : ℕ
  b : ℕ
  run : OnlineAssets.Stock f.spec l c t a b

def Supplies (build : X → Resources) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ x : X, (build x).f.spec.η = η

structure Trial where
  f : Guard Plan
  c : ℕ
  a : ℕ
  run : Executes f.spec c a

def Restarts (build : X → Trial) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ x : X, Warm (build x).f.spec ε

structure Station where
  f : Guard OnlineLocal.StationRun.Family
  l : ℕ
  c : ℕ
  run : OnlineLocal.StationRun.Equipped f.spec l c

def Serves (build : X → Station) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ x D P, 0 < D ∧
    OnlineLocal.StationRun.Available (build x).f.spec ε (build x).l D P

structure Boundary where
  f : Guard OnlineLocal.Border.ToolsPlan
  c : ℕ
  a : ℕ
  run : OnlineLocal.Border.Executes f.spec c a

def Borders (build : X → Boundary) : Prop :=
  ∃ x : X, OnlineLocal.Border.Rated (build x).f.spec

structure Routine where
  f : Guard Plan
  c : ℕ
  a : ℕ
  run : BoundedExec f.spec c a

def Begins (build : X → Routine) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ x : X, Batch (build x).f.spec ε

def Finishes (build : X → Routine) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ B : ℕ, ∃ x : X,
    Rated (build x).f.spec (Stage.slack (18/25) B) (fun _ => 0) (599/200+ε)

def Advances (build : X → Routine) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ B : ℕ, ∃ (x : X) (B' : ℕ),
    Rated (build x).f.spec (Stage.slack (199/200) B) (Stage.slack (18/25) B') (599/200+ε)

end Rank2.Device
