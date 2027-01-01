import FastLDMI.Global.Windowed.Surface

/-! # Exposed and hidden nodes at the boundary of activity -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Windowed
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual Seek Vault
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


theorem closed_below (off : ¬ Active keep (fork C h q l φ x a))
    (u : Active keep B₁) :
    Within B₁ (fork C h q l φ x a) ↔ Member C (Store.mk x a) B₁ := by
  constructor
  · intro t
    unfold Vault.fork at t
    cases t with
    | self => exact (off u).elim
    | fork s z => exact ⟨_,s,z⟩
  rintro ⟨i,p,r⟩
  exact .fork p r

theorem partial_fork (off : ¬ Active keep (fork C h q l φ x a)) :
    Partial c₀ keep R₀ F₀ (fork C h q l φ x a) ↔ Ready c₀ keep R₀ F₀ C (Store.mk x a) := by
  constructor
  · intro w
    constructor
    · intro A p z
      obtain ⟨B,v,y,e,k⟩ := w.cover _ ((closed_below off z).mpr p) z
      exact ⟨_,(closed_below off y).mp v,y,e,k⟩
    exact fun i p m => w.free _ p fun _ z f => m _ ((closed_below off f).mp z) f
  intro w
  constructor
  · intro A p z
    obtain ⟨B,v,y,e,k⟩ := w.cover _ ((closed_below off z).mp p) z
    exact ⟨_,(closed_below off y).mpr v,y,e,k⟩
  exact fun i p m => w.free _ p fun _ z f => m _ ((closed_below off f).mpr z) f

def Leaf (A : Node V K) := match A.tree with | .fork .. => False | _ => True

theorem Leaf.within (a : Leaf A) (f : Within B₁ A) : B₁ = A := by
  cases f with
  | self => rfl
  | fork => exact False.elim a

theorem partial_leaf (s : Stock c₀.γ c₀.d) (a : Leaf A)
    (off : ¬Active keep A) :
    Partial c₀ keep R₀ F₀ A ↔ Basic c₀.d A.scope F₀ := by
  have y (B : Node V K) (m : Within B A) (k : Active keep B) : False :=
    off (a.within m ▸ k)
  constructor
  · intro w
    have t (i : W) (u : area c₀.d A.scope i) :=
      w.free _ u (fun B m p => (y B m p).elim)
    constructor
    · intro i u g;rw [t i u,base,if_neg g.ne']
    intro i u;rw [t _ ((Depot.real s).mpr u),base,s.live,s.back i,if_pos rfl]
  intro w
  refine ⟨fun B m p => (y B m p).elim,?_⟩
  intro i t _
  by_cases e : c₀.d.tier i = 0
  · rw [base,if_pos e,← w.2 _ t.1,← s.zero _ e]
  rw [w.1 i t (Nat.pos_of_ne_zero e),base,if_neg e]

end
end FastLDMI.Global.Windowed
