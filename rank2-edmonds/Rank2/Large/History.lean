import Rank2.Large.Initialize
import Rank2.Large.ViewCost

/-! All accumulated equations and right probes are indexed by two
monotone requests. This separates the cost of replaying one label
from the cost of refreshing a whole batch. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Trial
open Matrix Finset Module Run Code Scheme Polynomial

variable {d m s q c b : ℕ} {I J C U B K : Type}
  [Fintype I] [Fintype J] [Fintype C] [Fintype U] [Fintype B]
  [Field K] {g : Gauge K} {z : Fin d → K}
  {D : Instance m I J K} {A : C × Bool → Matrix U (Line m) K}
  {P : Program d m s q c I J C U B} {M : Label m C}

structure Request (m : ℕ) (I B : Type) where
  rows : B → Finset (Line m)
  registers : B → Finset (AddrSet (Line m) I)

structure Request.Larger (a a' : Request m I B) : Prop where
  rows : ∀ j, a.rows j ⊆ a'.rows j
  registers : ∀ j, a.registers j ⊆ a'.registers j

def Request.blank (m : ℕ) (I B : Type) : Request m I B :=
  ⟨fun _ => ∅,fun _ => ∅⟩

def request (P : Program d m s q c I J C U B) (v : View m I J C U) : Request m I B :=
  ⟨P.batches.right v.p v.site,P.batches.registry v.p v.site⟩

structure Slots (m q : ℕ) (J B : Type) where
  marks : B → Finset J
  masks : MasksAt B m q

structure History (m s q : ℕ) (I J B K : Type) [Field K] where
  marks : B → Finset J
  bank : B → Cache.Data J (Line m) K s
  levels : Layers B (AddrSet (Line m) I) K m s q

def History.slots (y : History m s q I J B K) : Slots m q J B :=
  ⟨y.marks,Layers.masks y.levels⟩

abbrev History.Tape (m s q : ℕ) (I J B : Type) :=
  Both (Bank.Sheet B J (Line m) s) (Layers.Tape B (AddrSet (Line m) I) m s q)

def History.tape (y : History m s q I J B K) : History.Tape m s q I J B K :=
  (Bank.sheet y.bank,Layers.tape y.levels)

structure History.SoundAt (P : Program d m s q c I J C U B) (g : Gauge K) (b : ℕ)
    (D : Instance m I J K) (t : Control m s I J C U K) (a : Request m I B)
    (y : History m s q I J B K) : Prop where
  bank : Bank.Ready g P.kernels.N b D.Rᵀ ⊥ a.rows y.marks y.bank
  levels : Layers.Sound g P.kernels.N (P.level b) (raw D.C D.L)
    t.p a.registers (D.epoch t.site t.p t.back) y.levels

abbrev History.Sound (P : Program d m s q c I J C U B) (g : Gauge K) (b : ℕ)
    (D : Instance m I J K) (t : Control m s I J C U K) :=
  History.SoundAt P g b D t (request P t.toView)

structure History.Next (y y' : History m s q I J B K) : Prop where
  marks : ∀ j, y.marks j ⊆ y'.marks j
  levels : Layers.Grows y.levels y'.levels

variable {t t' t'' : Control m s I J C U K} {i i' : Fin c} {j : ℕ} {x : Fin m → K}
  {y y' y'' : History m s q I J B K} {v v' v'' : View m I J C U}
  {a a' a'' : Request m I B}

omit [Fintype I] [Fintype J] [Fintype B] in
theorem History.Next.refl (y : History m s q I J B K) : y.Next y :=
  ⟨fun _ => Subset.rfl,.refl _⟩

omit [Fintype I] [Fintype J] [Fintype B] in
theorem History.Next.trans (h : y.Next y') (h' : y'.Next y'') : y.Next y'' :=
  ⟨fun j => (h.marks j).trans (h'.marks j),h.levels.trans h'.levels⟩

omit [Fintype I] [Fintype B] in
theorem Request.Larger.refl (a : Request m I B) : a.Larger a :=
  ⟨fun _ => Subset.rfl,fun _ => Subset.rfl⟩

omit [Fintype U] [Fintype B] in
theorem View.Next.request_le (h : v.Next v') (P : Program d m s q c I J C U B) :
    (request P v).Larger (request P v') :=
  ⟨P.batches.right_monotone h.zones h.coords,P.batches.registry_monotone h.zones h.coords h.left⟩

namespace Program
variable (P)

def historyCost (a a' : Request m I B) (y y' : History m s q I J B K) :=
  Bank.fee P.kernels.N s P.kernels.t 0 0 0 0 a.rows a'.rows y.marks y'.marks +
  Layers.tally P.kernels.N P.kernels.t (Fintype.card C)
    a.registers a'.registers y.levels y'.levels

def historyCap :=
  Fintype.card B * Bank.cap P.kernels.N s P.kernels.t 0 0 +
    q * (Fintype.card B * Bank.cap P.kernels.N s P.kernels.t (Fintype.card C*2) 4)

omit [Fintype U] in
theorem history_self (a : Request m I B) (y : History m s q I J B K) :
    P.historyCost a a y y = 0 := by
  rw [historyCost, Bank.fee_self, Layers.tally_self,Nat.add_zero]

omit [Fintype U] in
theorem history_join (ha : a.Larger a') (ha' : a'.Larger a'')
    (hy : y.Next y') (hy' : y'.Next y'') :
    P.historyCost a a' y y' + P.historyCost a' a'' y' y'' = P.historyCost a a'' y y'' := by
  unfold historyCost
  rw [add_add_add_comm, Bank.fee_join _ _ _ _ _ le_rfl le_rfl ha.rows ha'.rows hy.marks hy'.marks,
    Layers.tally_join _ _ _ hy.levels hy'.levels ha.registers ha'.registers]

theorem history_fit (hf : P.Fits) :
    P.historyCost a a' y y' ≤ P.historyCap :=
  Nat.add_le_add (Bank.fee_cap (Nat.zero_le _) hf.labels hf.cols)
    (Layers.tally_le hf.data ((line_size m).ge.trans hf.labels))

end Program
end Rank2.Large.Trial
