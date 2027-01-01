import WLMI.Language.Skeleton

/-! # Fair tapes specified solely by the erased source -/
noncomputable section
namespace WLMI.Twin
open LV

namespace Draw

def Space : Draw → Type
  | .empty => Unit
  | .fair => Bool
  | .pair a b => Space a × Space b
  | .array n a => Fin n → Space a

def source : (d : Draw) → Source d.Space
  | .empty => .empty
  | .fair => .fair
  | .pair a b => .pair (source a) (source b)
  | .array n a => .array n (source a)

def load {K : Type u} : (d : Draw) → d.Space → Value K
  | .empty, _ => .unit
  | .fair, x => .bit x
  | .pair a b, x => .prod (load a x.1) (load b x.2)
  | .array _ a, x => .array fun i => load a (x i)

instance (d : Draw) : Fintype d.Space := d.source.space

end Draw

variable {K Ω Γ : Type} {W : Link Ω Γ} {p : Source Ω} {q : Source Γ}

theorem tape_cost (s : Source Ω) : (draw s).source.cost = s.cost := by
  induction s <;> simp_all only [draw,Draw.source,Source.cost]

theorem tape_bits (s : Source Ω) : (draw s).source.bits = s.bits := by
  induction s <;> simp_all only [draw,Draw.source,Source.bits]

theorem Tapes.loader (K : Type) (h : Tapes W p q) :
    ∃ e : Ω ≃ (draw p).Space, ∀ w : Ω, (draw p).load (K:=K) (e w) = W.repr w := by
  induction h with
  | empty => exact ⟨Equiv.refl _,fun _ => rfl⟩
  | fair => exact ⟨Equiv.refl _,fun _ => rfl⟩
  | @pair _ _ I _ _ J a _ _ b _ _ ia ib =>
    obtain ⟨e,he⟩ := ia
    obtain ⟨f,hf⟩ := ib
    refine ⟨Equiv.prodCongr e f,fun w => ?_⟩
    exact congrArg₂ Value.prod (he w.1) (hf w.2)
  | @array _ _ I n a _ _ ih =>
    obtain ⟨e,he⟩ := ih
    refine ⟨Equiv.arrowCongr (Equiv.refl _) e,fun w => ?_⟩
    exact congrArg Value.array (funext fun i => he (w i))

end WLMI.Twin
