import Rank2.Large.Order
import Rank2.Large.Aggregate

/-! Extend each of the level banks with the newly requested rows.
All extensions preserve the recorded equations exactly. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Layers
open Matrix Finset Module Submodule Bank LevelKernels Cache Residual

variable {m : ℕ} {J B T K : Type} [Field K] [DecidableEq K]
  [Fintype B] [Online.Address B] [Fintype T] [Online.Address T] [DecidableEq B] [DecidableEq T]
  {n s N b t H : ℕ} {S S' : B → Finset T} {g : Gauge K}
  {p : Zones (Fin m)} {A : Matrix (Line m) T K}
  {r : MM.Product (Line m) T (Fin s)}
  {x : Layers B T K m s n} {e : Epoch m J K}

def roll (r : MM.Product (Line m) T (Fin s)) (S S' : B → Finset T) :
    {n : ℕ} → MasksAt B m n → Flow (Tape B T m s n) (Tape B T m s n) (MasksAt B m n)
  | _, .nil => .ret .nil
  | _, .cons h z =>
    ((Bank.roll r S S' h).left (Mat (Line m) (Line m)) |>.left _).bind fun h' =>
      ((roll r S S' z).right _).map fun z' => .cons h' z'

def rollCost (N k : ℕ) := k*(22*N+4)

theorem roll_ok (hl : Limits r g A N b t H) (hs : ∀ i, S i ⊆ S' i)
    (hx : Layers.Sound g N b A p S e x) (a : ℕ) :
    ∃ y, Grows x y ∧ Layers.Sound g N b A p S' e y ∧
      Flow.Holds (roll r S S' (masks x)) (height g) (tape x) (tape y) (masks y)
        (n*rollCost N (Fintype.card B) + tally N t a S S' x y) (peak N H b) := by
  induction x generalizing e with
  | nil =>
    refine ⟨.nil,.nil,by trivial,?_⟩
    exact Flow.Holds.weaken (Flow.ret_spec _ _ _) (Nat.zero_le _) (Nat.zero_le _)
  | @cons n h x ih =>
    rw [Layers.Sound] at hx
    obtain ⟨J',T',hj,ht,hw⟩ := Bank.roll_ok hl hx.1.ready hs (a*2) 4
    let h' : Shelf B T K m s := ⟨h.V,J',T',h.chart⟩
    have hh : h'.Ready g N b A p S' := ⟨ht,hx.1.chart,hx.1.divide,hx.1.short⟩
    obtain ⟨y,hy,hy',hr⟩ := ih hx.2.2
    refine ⟨.cons h' y,.cons ⟨le_rfl,hj⟩ hy,?_,?_⟩
    · rw [Layers.Sound]
      exact ⟨hh,hx.2.1,hy'⟩
    · rw [masks,masks,roll,tape,tape,tally,Nat.succ_mul]
      refine Flow.Holds.weaken (Flow.Holds.bind
        ((hw.left (C := Mat (Line m) (Line m)) h.chart).left (C := Tape B T m s n) (tape x))
        ((hr.right (C := Layer B T m s) h'.tape).map fun z' => Series.cons J' z')) ?_ (by omega)
      dsimp only [h',rollCost,Shelf.tally]
      omega

end Rank2.Large.Layers
