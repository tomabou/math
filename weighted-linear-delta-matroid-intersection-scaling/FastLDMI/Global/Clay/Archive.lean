import FastLDMI.Global.Clay.Pair

/-! # The local saved values for the return transformation -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Clay
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D : Finset V} {N H R γ β : ℕ} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K}  {u : Record U K} {w : Record W K}
    {a : Axis U} {v : Axis V} {s : Slots U} {X Y : Info V K} {y z : V → K}
    {t : U → K}
    {l : List V} {C' : Finset V} {f : V → ℕ} {m : V → V} {o : V → Engine V K}
    {J F : Matrix U U K} {l₀ : ℤ} {n : ℕ}

    {Z : V → Spoke.Cell V K} {ind : V → U} {op : Heavy.Machine U K}
    {D₀ : Finset U}
    {ι : V → W} {d : List U} {D' : List (W → K)} {i' j' p : U} {F' : Matrix W V K}
    {w₀ : Sheet V U W K} {solver : Heavy.Solver U K}
    {ω : Axis W} {p₀ : Press.Layout U W} {src : (U → K) → ℕ → K}

open Delivery
variable {gift : Gift V W K} {S : Finset ℕ} {lo : Finset V}
    {G' E' : Matrix W V K} {Z' : Info V K} {σ τ : Stage W K} {raw : W → V}

variable (t₀ : Installed γ H C h w₀ X Y s op u p src p₀ gift)
    (v₀ : Good γ C h ι w₀)


def Clear (r : List W) (G : Matrix W V K) :=
  ∀ i ∈ r, G i = 0

def Saved (C : Finset V) (ι : V → W) (r : List W) (X : Info V K) (s : Stage W K)
    (F : Matrix W V K) :=
  ∃ G, Visible C ι G X ∧ Clear r G ∧ ∀ i ∈ r, F i = s.image G i

def Unchanged (C : Finset V) (ι : V → W) (r : List W) (F G : Matrix W V K) :=
  ∀ i, i ∉ C.image ι → i ∉ r → G i = F i

theorem Saved.rename {l' : List W} (z : Saved C ι l' X σ F') (y : ∀ i ∈ l', G' i = F' i) :
    Saved C ι l' X σ G' := by
  obtain ⟨G,w,b,e⟩ := z
  exact ⟨G,w,b,fun i g => (y i g).trans (e i g)⟩

def restore (C : Finset V) (ι : V → W) (raw : W → V) (r : List W) (X : Info V K)
    (F : Matrix W V K) :=
  Matrix.of fun i => if i ∈ r then 0 else if i ∈ C.image ι then X.physical (raw i) else F i

theorem restore_clear (C : Finset V) (ι : V → W) (raw : W → V) (r : List W) (X : Info V K)
    (F : Matrix W V K) : Clear r (restore C ι raw r X F) := by
  intro i g
  funext j;rw [restore,of_apply,if_pos g]

theorem restore_visible {r : List W} (z : Function.LeftInverse raw ι) (t : Pool ι r n)
    (C : Finset V) (X : Info V K) (F : Matrix W V K) : Visible C ι (restore C ι raw r X F) X := by
  intro i g
  have y : ι i ∉ r := fun v => t.off _ v i rfl
  funext j;rw [restore,of_apply,if_neg y,if_pos (mem_image_of_mem ι g),z i]

include t₀

theorem Installed.undo (f : Clear w₀.pool F') :
    gift.down.image (gift.up.image F') = F' := by
  rw [t₀.down,t₀.up]
  ext i j
  change ((Stage.image _ _).col j) i = _
  rw [Feed.image_col,Feed.image_col]
  refine congrFun (Press.inverse t₀.assigned.toPlaced t₀.core ?_) i
  intro r z
  exact congrFun (f _ (t₀.assigned.owned _ z)) j

theorem Installed.archive {i : U} (z : i ∈ op.special) (F : Matrix W V K) :
    gift.up.image F (p₀.archive i) = F (p₀.live i) := by
  rw [t₀.up]
  funext j
  change ((Stage.image _ _).col j) (p₀.archive i) = _
  simp only [emitted,Press.pair]; rw [Feed.image_col,Press.archive t₀.assigned.toPlaced z];rfl

theorem Installed.unmoved (f : ∀ i, r ≠ p₀.live i)
    (b : ∀ i ∈ op.special, r ≠ p₀.archive i) (F : Matrix W V K) :
    gift.up.image F r = F r := by
  rw [t₀.up]
  funext j
  change ((Stage.image _ _).col j) r = _
  rw [Feed.image_col]
  exact Press.untouched f b

include v₀

theorem Installed.same (F : Matrix W V K) :
    Unchanged C ι w₀.pool F (gift.up.image F) := by
  intro r a b
  refine t₀.unmoved (r:=r) (fun i z => a ?_) (fun i p y => b (y.symm ▸ t₀.assigned.owned i p)) F
  rw [z,t₀.address v₀]
  exact mem_image_of_mem _ (v₀.span.mem i)

theorem Installed.remember (m : Visible C ι F' X) (n : Visible C ι G' X)
    (u : Clear w₀.pool F') (v : Clear w₀.pool G') :
    ∀ r ∈ w₀.pool, gift.up.image F' r = gift.up.image G' r := by
  intro r z
  by_cases p : ∃ i ∈ op.special, r = p₀.archive i
  · obtain ⟨i,s,rfl⟩ := p
    rw [t₀.archive s,t₀.archive s,t₀.address v₀]
    exact (m _ (v₀.span.mem i)).trans (n _ (v₀.span.mem i)).symm
  push Not at p
  have f : ∀ i, r ≠ p₀.live i := by rw [t₀.address v₀]; exact fun i => v₀.pool.off _ z _
  rw [t₀.unmoved f p,t₀.unmoved f p,u r z,v r z]

end
end FastLDMI.Global.Clay
