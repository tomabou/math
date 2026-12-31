import Rank2.UniformForest.GuardCatalog
import Rank2.UniformForest.InteriorProduce

set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}

open Queue
open scoped Classical

namespace Protect
variable {D : Support m} {i j : Fin m} {z : Fin m → Fin 2}
    {l : Layout Y} {o : Ref Y}

open UniformDense

def message : Note m p → Travel.Rules m p
  | .empty => []
  | .inner v => stamp v
  | .outer i j c d mode => [.single (outward (.inl c) (.inl d) i j mode)]

theorem message_eq {s : Stamp D B (Fin p)} {v : Note m p} (h : Matches s v) :
    message v = s.guards := by
  cases s with
  | free => rw [show v = _ from h];rfl
  | inner a => obtain ⟨t,rfl,ht⟩ := h; exact stamp_eq ht
  | outer i j c d mode _ _ _ => rw [show v = _ from h];rfl

variable {notes : Notes m p}

@[macro_inline] def trees (l : Layout Y) (notes : Notes m p) (z : Fin m → Fin 2) :=
  visit (roots l).row.val (fun o =>
    Trail.tie (Trail.trace l o) (l.road o) Board.live z ++ message (notes.get o.root))

theorem trees_eq (h : Coded (Y:=Y) Y.stamp notes) :
    trees l notes z = Y.guards z := by
  refine visited _ (fun _ => rfl) ?_
  intro o
  rw [Trail.tie_eq (Trail.trace_ok l o) (l.fits o),o.ok,message_eq (h o.job.spec)]
  rfl


variable {X : Pointers Y.forest.active p}

def attached (u : Activation.Spots m p) (i : Fin m) : Travel.Rules m p :=
  match u.read i with
  | none => []
  | some j => [.single (Circuit.entry (i,j.1) (.inl j.2))]

@[macro_inline] def pointers (l : Layout Y) (x : Pins X) :=
  visit (live _ l.valid).row.val (fun i => attached x.saved i.val)

theorem pointers_eq (x : Pins X) :
    pointers l x = X.guards := by
  refine visited _ (fun _ => rfl) ?_
  intro i
  dsimp only
  rw [attached,x.correct,dite_eq_left i.property]
  rfl

@[macro_inline] def basic (l : Layout Y) (x : Pins X)
    (notes : Notes m p) (z : Fin m → Fin 2) (a : Travel.Rules m p) :
    Run (Travel.Rules m p) :=
  let u := trees l notes z
  let v := pointers l x
  .step (u ++ (a ++ v)) (2*Catalog.charge m+256*(weight u+weight v+m+1))

abbrev price (m : ℕ) := 2*Catalog.charge m+256*(24468*m+8*m+m+1)

theorem paid (h : Coded (Y:=Y) Y.stamp notes)
    (x : Pins X) (a : Travel.Rules m p) :
    Post (basic l x notes z a) (price m) 0
      (fun r => r = Y.guards z ++ (a ++ X.guards)) := by
  unfold basic
  rw [trees_eq h,pointers_eq]
  exact ⟨rfl,Nat.add_le_add_left (Nat.mul_le_mul_left _ (by
    have h₀ := Y.weight_le z
    have h₁ := X.weight_le
    omega)) _,le_rfl⟩
end Protect
end Rank2.UniformForest.Interior
