import NR15.Tier.StudyPull
import NR15.Tier.StudyThrough

/-! A test transported to the exposed frame pairs with every
original coordinate as it did before compression. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Phys NR53.Phys.Bands Finset Matrix Skew Skew.Hubs Front Wedge Classical
open Packing PlateUse Level NR15.Trace
open Wire.Reader
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ}
  {root mate : Fin n → Fin n} {A B : Matrix (Fin n) (Fin n) F}
  {u : Fin n → Fin n → F}
  {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]
  {T : Board F (Fin n) E V} {D : Trail V} {g : E → Key n}
  {x : Cabinet F} {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}

def out (x : Cabinet F) (a : Mem F) := Pull.external (run x,a)
def fetch (n : ℕ) (a : Mem F) (i : Fin n) := a i.val

theorem work {K W} (e : width x = n)
    (c : Computed x root A u K W) (a : Mem F) :
    Matrix.of W *ᵥ fetch n (out x a) = fetch n a := by
  subst n
  let y : Pull.Task F := (run x,a)
  have r : Pull.W y = W := funext fun i => funext fun j => c.visible i j
  have v : Pull.Valid y := by
    intro j b
    obtain ⟨k,l,w⟩ := c.dirty j b
    exact ⟨k,Nat.lt_succ_of_lt l,w⟩
  exact r ▸ Pull.compute y (Nat.succ_pos _) v (by rw [r];exact c.injective)

theorem separate {R : Fin n → V → F} (h : Wire.Trace T root (currentPin n x) A (entries n x) u R)
    (q : Source x root A u) :
    Wire.Trace T root (currentPin n x) (Sector.inside (currentPin n x) A) 0 u R := by
  refine { h with form := ?_ }
  intro i k
  rw [zero_mulVec,dotProduct_zero,add_zero]
  exact add_right_cancel ((Wire.full q.model.view q.model.clean i k).symm.trans (h.form i k))

set_option maxHeartbeats 1000000
theorem visible (c : Print.Effective x T D g root M)
    (m : Source x root A u) (w : Mates root mate) :
    Together x root ∧ ∃ U : Axes F root, Model x mate (fun _ => 0) U T A (entries n x) ∧
      ∀ (a : Mem F) (y : Fin n → F), fetch n a = U.cov y →
        ∀ i, fetch n (out x a) ⬝ᵥ u i = y i := by
  obtain ⟨l,U,R,q,t,p⟩ := through c.sound w c.trace (slice_zero c.sound) m.model
  refine ⟨l,U,q,?_⟩
  obtain ⟨d,b⟩ := c.listed
  have f := printed c b
  have s : Wire.Simple (Print.book x T) := Wire.simple c.valid m.model.alt (inset c.trace) (inner c.trace)
  have z := c.valid.colors m.legal m.tones
  have h := Wire.finish (separate t m) (Wire.full m.model.view m.model.clean) (prices n x)
  have j := f.solution s
  let X := Wire.canon (Print.book x T) (Print.order d)
    (Wire.GridOp.solved (count x) ((directory x).1+1) n (prepare (Print.file x)).2)
  let W := Wire.view (Wire.port T) X
  obtain ⟨K,W',r⟩ := compute c m ⟨R,separate t m⟩
  have same : W' = W := by
    funext i k
    rw [← r.visible]
    unfold W X Wire.GridOp.solved
    rw [boxed c b]
    exact at_port c b _ i k
  intro a y e i
  have k := work c.sound.dim r a
  rw [same] at k
  rw [h.read j s (Print.order d),expose,k,e]
  have v : Wire.primary (Print.book x T) (Wire.lift R) i = U.vec (axis F i) := p i
  rw [v,U.pairing,dot_axis]

end NR15.Tier.Study
