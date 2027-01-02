import NR15.Tier.WireOwner
import NR15.Tier.WireBases
import NR15.Tier.WireClean
import NR15.Tier.WireExtract
import NR15.Tier.SectorPack

/-! A single global read precedes the split into top parts.
Both the ordinary form and the map back to exposed axes use
the same triangular solve. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Wire.Reader
open NR53 NR53.Phys NR53.Skew Classical Matrix Finset NR53.Front NR53.Wedge
open NR53.Phys.Bands NR53.Phys.Bands.Level
variable {F : Type} [Field F] [DecidableEq F]

abbrev Image (F : Type) := File F × Mem ℕ × Grid F × Grid F
def read (f : File F) : Image F := (f,pointers f,GridOp.result (prepare f))
def run (x : Cabinet F) : Image F := read (Print.file x)

variable {E V : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {n : ℕ} {x : Cabinet F} {T : Board F (Fin n) E V} {D : Trail V} {g : E → Key n}
  {root : Fin n → Fin n} {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}
  {d : Fin (directory x).1 ≃ E} {A K : Matrix (Fin n) (Fin n) F}
  {u W : Fin n → Fin n → F}
abbrev paint (n : ℕ) (x : Cabinet F) := Front.paint n x.1.1
abbrev prices (n : ℕ) (x : Cabinet F) := evalAt n x.1.1.1.2

structure Computed (x : Cabinet F) (root : Fin n → Fin n)
    (A : Matrix (Fin n) (Fin n) F) (u : Fin n → Fin n → F)
    (K : Matrix (Fin n) (Fin n) F) (W : Fin n → Fin n → F) : Prop where
  alt : Alt K
  opposite : ∀ i k, K i k ≠ 0 → paint n x i + paint n x k = 0
  owner : ∀ i k, W i k ≠ 0 → currentPin n x k = currentPin n x i
  side : ∀ i k, W i k ≠ 0 → paint n x k = paint n x i
  injective : Function.Injective (extend (F:=F) W)
  evaluation : ∀ (a : Alt A) (l : List (Fin n)), Board.Saturated root {i | i ∈ l} →
    push (extend W) ((matrixForm alt).C (term F l)) =
      push (extend u) ((matrixForm a).C (term F l))
  bases : ∀ Y, Board.Saturated root Y → (NonsingularOn A Y ↔ NonsingularOn K Y)
  output : ∀ i j : Fin n, i.val < count x → (run x).2.2.2 i.val j.val = K i j
  visible : ∀ i j : Fin n, exposed (run x).2.1 (run x).2.2.1 i.val j.val = W i j
  dirty : ∀ i : Fin n, (run x).2.1 i.val ≠ 0 →
    ∃ k < (directory x).1, Print.pivot (run x).1 k = i.val ∧ (run x).2.1 i.val = k+1

structure Source (x : Cabinet F) (root : Fin n → Fin n)
    (A : Matrix (Fin n) (Fin n) F) (u : Fin n → Fin n → F) : Prop where
  model : Settlement A root (paint n x) (prices n x) (piles n x) (currentPin n x) (entries n x) u
  alt : Alt A
  legal : Board.Legal (paint n x) (prices n x) (entries n x)
  tones : ∀ i k, currentPin n x i = currentPin n x k → prices n x i % 2 = prices n x k % 2

theorem boxed (c : Print.Effective x T D g root M) (_u : Print.Full x g d) :
    GridOp.box (count x) ((directory x).1+1) n (prepare (Print.file x)).2 =
      prepare (Print.file x) := by
  rw [← c.sound.dim]
  rfl

theorem compute (c : Print.Effective x T D g root M) (m : Source x root A u)
    (t : ∃ R, Trace T root (currentPin n x) (Sector.inside (currentPin n x) A) 0 u R) :
    ∃ K W, Computed x root A u K W := by
  obtain ⟨d,b⟩ := c.listed
  obtain ⟨R,y⟩ := t
  have f := printed c b
  have s : Wire.Simple (Print.book x T) := simple c.valid m.model.alt (inset c.trace) (inner c.trace)
  have z := c.valid.colors m.legal m.tones
  have h := finish y (full m.model.view m.model.clean) (prices n x)
  have q := f.solution s
  let X := canon (Print.book x T) (Print.order d)
    (GridOp.solved (count x) ((directory x).1+1) n (prepare (Print.file x)).2)
  refine ⟨kernel (Print.book x T) X,view (port T) X,kernel_alt s.alt X,
    fun _ _ => opposite s q z (Print.order d),fun _ _ => owner c.valid (inset c.trace) s q (Print.order d),
    fun _ _ => sign c.valid s q (Print.order d) z,h.injective q s (Print.order d) (onto m.model),
    fun a l => h.evaluation q s (Print.order d) a l,h.bases q s (Print.order d) m.alt,?_,?_,?_⟩
  · intro i j l
    have e := f.output s i j l
    unfold GridOp.solved at e
    rw [boxed c b] at e
    unfold X GridOp.solved
    rw [boxed c b]
    exact e
  · intro i j
    unfold X GridOp.solved
    rw [boxed c b]
    exact at_port c b _ i j
  intro i l
  obtain ⟨k,v,e⟩ := dirty c b i l
  exact ⟨k.val,k.isLt,((b k).name c.sound).trans (congrArg Fin.val v),e⟩

end NR15.Tier.Wire.Reader
