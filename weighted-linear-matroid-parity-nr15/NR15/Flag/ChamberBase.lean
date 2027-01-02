import NR15.Flag.BlankKeys
import NR15.Flag.WharfIron
import NR15.Flag.WharfMarble
import NR15.Flag.PulseSafe
import NR15.Flag.SampleValid
import NR15.Flag.SampleRate
import NR15.Flag.ClothPool
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Chamber
open NR53 NR53.Phys NR53.Front NR53.Phys.Bands Finset Module NR15.Run
open NR15.Root NR15.Tier NR15.Flag.Ordered NR15.Flag.Numerical
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N m n k t K M r h J S L : ℕ} {U : Type}
    {x : Cabinet F} {Y : Publication F N (Fin m)}
    {τ : Reprice.Task U N} {f : Fin m → U} {pay : Fin m → ℤ}
    {s : Fin N → ℤ} {uid : Fin N → ℕ} {E : Pullback F N}
    {A : Matrix (Fin N) (Fin N) F} {alt : NR53.Skew.Alt A}
    {p : Level.Sound N x} {q : Fold.Slot x} {δ : ℝ}

/-- A mathematical face of the transfer process. Only packet, shift, and limit
are present as numerical fields. -/
structure Cell (F : Type) [Field F] (N m : ℕ) where
  level : ℕ
  pivot : Fin N
  physical : Fin N → Fin N → F
  data : Ledger F N (Fin m)
  value : Fin data.n → Fin N → F
  packet : Bundle.Packet
  shift : ℤ
  limit : ℕ

variable {a b : Cell F N m}
def face (a : Cell F N m) : Pulse.Face F N (Fin m) :=
  ⟨a.level,a.pivot,a.data,a.packet,a.shift⟩

def node (x : Cabinet F) (E : Pullback F N) (a : Cell F N m) :=
  Flood.atNode x E a.level a.pivot a.physical a.shift a.data a.value a.packet a.limit

structure Live (x : Cabinet F) (Y : Publication F N (Fin m))
    (s : Fin N → ℤ) (a : Cell F N m) : Prop where
  inside : AtCell x Y s a.level a.pivot a.data
  physical : Physical x s a.level a.pivot a.physical
  under : Under x a.level a.pivot s a.data a.value
  stores : Bundle.Stores a.data a.packet
  low : ∀ i : Fin a.data.n, Bundle.name a.packet i.val < a.limit

theorem Live.ready (g : Live x Y s a)
    (l : Tide x A τ f pay s Y alt E 0) (h : Level.Sound N x) :
    Station.Ready s (node x E a) :=
  Flood.ready_node l h _ _ g.physical g.under g.stores g.low

theorem Live.size (g : Live x Y s a)
    (u : Level.cell x a.level a.pivot ⊆ ↑(Fold.Body p q)) :
    a.packet.1.1+1 ≤ Ridge.rows p q false := by
  have h := g.inside.width (S:=Fold.Body p q) u
  change Bundle.count a.packet + 1 ≤ _
  rw [g.stores.len]
  exact h

theorem Live.pool (g : Live x Y s a) (dye : Paint x s)
    (u : Level.cell x a.level a.pivot ⊆ ↑(Fold.Body p q)) (c : Bool) :
    #(Bundle.pool a.packet c) ≤ Ridge.rows p q c :=
  g.inside.small dye.white u g.stores p q c Subset.rfl

def content (x : Cabinet F) (E : Pullback F N) (s : Fin N → ℤ)
    (uid : Fin N → ℕ) (a : Cell F N m) : Mix.Reg F N :=
  Station.direct s uid (node x E a).chart (node x E a)

def emits (x : Cabinet F) (E : Pullback F N) (s : Fin N → ℤ)
    (uid : Fin N → ℕ) (p : Level.Sound N x)
    (Ψ : ℕ → Dual F (Fin N → F)) (q : Fold.Slot x) (d : Bool)
    (G : Grid F) (a : Cell F N m) :=
  ∀ i v, content x E s uid a false i v → Torch.Emits p Ψ q d G i v

end NR15.Flag.Aux.Chamber
