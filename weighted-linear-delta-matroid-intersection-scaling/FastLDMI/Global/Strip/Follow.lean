import FastLDMI.Global.Strip.Route

/-! # The preorder markers give the maximal same-band segments -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Strip
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual Seek Vault Windowed
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {T T' : Store V K} {B L M : Matrix V V K} {q r : V → ℤ} {x y : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A B₁ A₁ A₂ : Node V K} {a' : V → Twig V K}
    {s : List V} {b : Entry V W K}

    {Y' : Matrix V V K} {w : Book V K} {c : Entry V W K}

    {keep : Mask V} {l' : ℤ} {F F' J J' : Matrix V V K}

open Delivery
variable {R₀ R₁ : Register V W K} {F₀ F₁ : Matrix W V K} {r₀ : W}
    {cell : Spoke.Cell V K} {gift : Gift V W K} {Z : Info V K} {buckets : Finset ℕ}
    {G : Depot.Grid V W} {pool : List W}

variable {c₀ : Settings V W}

variable {S₁ S₂ : Script V W K} {R₂ : Register V W K} {F₂ : Matrix W V K}

variable {phase : Bool} {solver : Solver K}

variable {left right mid : Option (Node V K)} {blocks : List (Script V W K)} {δ : ℕ}


theorem first_child (w : HeavyFirst s C m j) (t : Spoke.Top C m j)
    (y : ∀ i ∈ sons C m, Route v (enter (Depot.level C) (family C m q a i)) (z i) none) :
    Route v (enter (Depot.level C) (family C m q a j)) (s.flatMap z) none := by
  cases s with
  | nil => cases w.2
  | cons i s =>
    have e : i = j := Option.some.inj w.2
    subst i
    refine (y _ t.1).append (Route.many ?_)
    intro i k
    have r : i ∈ sons C m := w.1.2 ▸ List.mem_toFinset.mpr (List.mem_cons_of_mem _ k)
    have n : i ≠ j := fun h => (List.nodup_cons.mp w.1.1).1 (h ▸ k)
    have g := y i r
    rwa [side_drop t r n] at g

theorem route (a : Outline v γ d u A S) : Route v (enter u A) S none := by
  induction a with
  | @point _ C h q _ => exact .cons (v:=v) (b:=Manual.leaf W C h q (.point : Twig V K)) (.nil _)
  | @pair _ C h q F J _ _ => exact .cons (v:=v) (b:=Manual.leaf W C h q (.pair F J)) (.nil _)
  | @fork u C h q l φ x a p order s z w b f k ih =>
    have h₀ := first_child f b.best ih
    rw [b.heavy] at h₀
    have t : source (Manual.parent u C h q (.fork l φ x a) p) =
        enter u ⟨C,h,q,.fork l φ x a⟩ := by simp [source,Manual.parent,enter]
    rw [← t];exact .cons h₀

theorem entire (g : Whole v γ d C T S) : Route v none S none := by
  obtain ⟨l,s,t,k,rfl⟩ := g.layout
  refine Route.many fun i p => ?_
  have y := route (k i (t.2 ▸ List.mem_toFinset.mpr p))
  rwa [start_root] at y

theorem entered (v₀ : enter u A = some A₁) :
    A₁ = A ∧ Depot.level A.scope = u ∧ ¬Leaf A := by
  cases e : A.tree <;> simp only [enter,Leaf,e] at v₀ ⊢ <;> try contradiction
  split at v₀
  · exact ⟨(Option.some.inj v₀).symm,by symm;assumption,not_false⟩
  contradiction

theorem same (v₀ : descent v A = some A₁) (w : Live P A) :
    A₁.scope ⊆ A.scope ∧ A₁.scope.card < A.scope.card ∧
      Within A₁ A ∧ Depot.level A₁.scope = Depot.level A.scope ∧ ¬ Leaf A₁ := by
  cases A with
  | mk C h q t =>
    cases t with
    | point | pair => cases v₀
    | fork l φ x a =>
      obtain ⟨_,z⟩ := live_surface w
      have s := (hub_ok v z w.center).1
      simp only [descent] at v₀
      obtain ⟨rfl,u,n⟩ := entered v₀
      exact ⟨smaller ..,(w.child s).2,.fork s (.self _),u,n⟩

end
end FastLDMI.Global.Strip
