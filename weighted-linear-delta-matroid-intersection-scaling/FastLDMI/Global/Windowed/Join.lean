import FastLDMI.Global.Windowed.Closed

/-! # Correctness at a newly inserted or removed prefix -/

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

variable {phase : Bool} {solver : Solver K}


theorem combine (g : Licensed c₀ ω solver) (a₀ : Good P)
    (v : Seek.Form c₀.v c₀.γ c₀.d P b) (m : Live P b.toNode)
    (p : ¬Active keep b.toNode)
    (d₁ : ∀ R₀ F₀, Loose c₀ R₀ F₀ b.toNode →
      ∃ F₁, Sweep false c₀ ω solver P keep S R₀ F₀ R₀ F₁ ∧
        Partial c₀ keep R₀ F₁ b.toNode ∧ Apart c₀.d b.scope R₀ R₀ F₀ F₁)
    (d₂ : ∀ R₀ F₀, Partial c₀ keep R₀ F₀ b.toNode →
      ∃ R₁ F₁, Sweep true c₀ ω solver P keep S R₁ F₁ R₀ F₀ ∧
        Loose c₀ R₁ F₁ b.toNode ∧ Apart c₀.d b.scope R₀ R₁ F₀ F₁) :
    Related c₀ ω solver P keep b.toNode (b::S) := by
  constructor
  · intro R₀ F₀ y
    obtain ⟨_,t,h,u⟩ := erase (ω:=ω) (solver:=solver) g.deposit v m p y
    obtain ⟨_,r,k,x⟩ := d₁ _ _ h
    exact ⟨_,.cons t r,k,u.trans x⟩
  intro R₀ F₀ y
  obtain ⟨_,_,r,k,x⟩ := d₂ _ _ y
  obtain ⟨_,_,t,h,u⟩ := insert_step g a₀ v m p k
  exact ⟨_,_,.cons t r,h,x.trans u⟩

theorem loose_leaf (z : Leaf A) : Loose c₀ R₀ F₀ A ↔ Basic c₀.d A.scope F₀ := by
  cases e : A.tree <;> simp [Leaf,Vault.Loose,e] at z ⊢

theorem from_leaf (g : Licensed c₀ ω solver) (a₀ : Good P)
    (v : Seek.Form c₀.v c₀.γ c₀.d P b) (m : Live P b.toNode)
    (p : ¬Active keep b.toNode) (w : Leaf b.toNode) :
    Related c₀ ω solver P keep b.toNode [b] :=
  combine g a₀ v m p
    (fun _ _ t => ⟨_,.nil ..,(partial_leaf g.deposit w p).mpr ((loose_leaf w).mp t),.unchanged ..⟩)
    (fun _ _ t => ⟨_,_,.nil ..,(loose_leaf w).mpr ((partial_leaf g.deposit w p).mp t),.unchanged ..⟩)

theorem lower_tree (m : Live P (fork C h q l φ x a)) :
    ∃ L, Forest P (inside C) (Store.mk x a) L := by
  obtain ⟨_,m⟩ := m
  change Real P _ _ _ _ (.fork l φ x a) at m
  cases m with | fork x g => exact ⟨_,x.low,g⟩

end
end FastLDMI.Global.Windowed
