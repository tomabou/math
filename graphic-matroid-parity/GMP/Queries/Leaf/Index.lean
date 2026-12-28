import GMP.Queries.Stack.Base
import GMP.Structures.Mapped

/-!
# Individual comparisons at the last depth

Before every registration or erasure the leaf obtains an actual
template from the shared environment. The cost of generating the
template is part of the bound for the same operation. No table of
precomputed templates indexed by every possible address is used.
-/

namespace GMP.Queries.Leaf

open GMP.Cost GMP.Structures GMP.Structures.Mutations
open Stack Keys.Index
open Keys (Bit)

abbrev Template (X Z U : Type) := Generation.WithState Z X U

def Produces {X Z U : Type} (p : Template X Z U) (z : Z) (g : X → U) (c : ℕ) :=
  ∀ x, (p (z,x)).1 = (z,g x) ∧ (p (z,x)).2 ≤ c

variable {X U Z Y : Type} {M h c : ℕ} {z : Z} {t : Keys.Test U Y}
  {p : Template X Z U} {g : X → U} {rate : ℕ → ℕ}
  {x y : Multiset (Row X)} {cmd : Command (Row X)}

def label (g : X → U) (x : Row X) : Row U := (x.1,g x.2)

def seen (M h : ℕ) (t : Keys.Test U Y) (g : X → U) (s : State) (x : Multiset (Row X)) :=
  Stored t M h s (x.map (label g))

def update (p : Template X Z U) (t : Keys.Test U Y) : Action X State Z :=
  fun w =>
  Cost.bind (frame p ((w.1.1,w.2.1,w.2.2.1),w.1.2,w.2.2.2)) fun v =>
  let r := frame (change t) (v.2.1,v.1.1,v.1.2.1,v.1.2.2,v.2.2)
  ((r.1.2,r.1.1),r.2)

theorem update_checked (a : Checked Bit p) (w : Works t rate) :
    Checked Bit (update p t) := by certify_cost [w.checkedChange]

theorem legal (l : Legal M x) (g : X → U) : Legal M (x.map (label g)) := by
  constructor
  · rw [Multiset.map_map]; exact l.distinct
  · intro a v
    obtain ⟨r,e,rfl⟩ := Multiset.mem_map.mp v
    exact l.good r e

theorem toggle (e : Toggle cmd x y) (g : X → U) :
    Toggle (cmd.1,label g cmd.2) (x.map (label g)) (y.map (label g)) := by
  rcases cmd with ⟨b,x⟩
  cases b <;> simp only [Toggle,Bool.false_eq_true,ite_false,ite_true] at e ⊢ <;>
    rw [e,Multiset.map_cons]

def cost (c u : ℕ) := c+u+1

theorem changes (a : Produces p z g c) (w : Works t rate) (M h : ℕ) :
    Supports (update p t) (Legal M) (fun s x => s.2 = z ∧ seen M h t g s.1 x)
      (cost c (rate h)) := by
  refine ⟨fun l k => k.shrink l,?_⟩
  rintro ⟨s,u⟩ x y cmd ⟨rfl,k⟩ l j step
  obtain ⟨m,b⟩ := (w.mutate M h).change k (legal l g) (legal j g) (toggle step g)
  obtain ⟨e,r⟩ := a cmd.2.2
  simp only [update,frame,Cost.bind,e]
  refine ⟨⟨True.intro,m⟩,?_⟩
  exact Nat.add_le_add_right (Nat.add_le_add r b) 1

theorem funded (a : Produces p z g c) (w : Works t rate) (M h : ℕ) :
    Funded (update p t) (Legal M) (held z (free (seen M h t g)))
      (cost c (rate h)) :=
  (changes a w M h).funded

end GMP.Queries.Leaf
