import GMP.Mutual.Principal

/-!
# One original or shortened correction on each side
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset
open Harmonic GMP.Local

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {C E : SignalSpace n m}

open Sum
open scoped Classical Matrix

open Face.Stair

variable {J K : h.Peak} {p : h.Loose} {g : h.Group}
  {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug}
  {A L X Y : SignalSpace n m} {d : ℕ}

namespace Bag

variable {h} (B : h.Bag)

open GMP.Refresh Matrix

inductive Version (c : h.Terminal) : Option h.Peak → SignalSpace n m → Prop
  | full : Version c none (B.offset c)
  | localize {J : h.Peak} {X : SignalSpace n m}
      (delta : B.Discrepancy J (h.age c) (X + B.offset c)) :
      Version c (some J) X

def Separated (o p : Option h.Peak) : Prop :=
  ∀ J, o = some J → p ≠ some J

variable {o p₀ : Option h.Peak}

namespace Version

variable {B} (v : B.Version c₁ o X)

include v

theorem primary (nz : X x ≠ 0) : x ∈ B.U := by
  cases v with
  | full => exact B.offset_mem nz
  | localize d =>
    by_cases on : B.offset c₁ x = 0
    · exact (d.local_mem (x := x) (by rwa [Pi.add_apply,on,add_zero])).2
    exact B.offset_mem on

theorem linear (run : Change.Lineage G.matrix s t h.code)
    (tie : h.age c₁ + h.age c₂ = 2*k+1) (right : B.Unused c₂) :
    Refresh.restrict B.U (X + B.offset c₁) ⬝ᵥ B.K⁻¹ *ᵥ B.vector c₂ = 0 := by
  cases v with
  | full =>
    have zero : B.offset c₁ + B.offset c₁ = 0 := by
      funext x
      exact CharTwo.add_self_eq_zero _
    rw [zero,show Refresh.restrict B.U 0 = 0 from rfl,zero_dotProduct]
  | localize d =>
    obtain ⟨C,sol⟩ := B.solution c₂
    rw [B.solved_K run sol right,B.pairing_restrict (fun _ nz => (d.local_mem nz).2)]
    exact d.opposite sol tie

theorem both (run : Change.Lineage G.matrix s t h.code)
    (w : B.Version c₂ p₀ Y) (apart : Separated o p₀) (tie : h.age c₁ + h.age c₂ = 2*k+1) :
    Refresh.restrict B.U (X + B.offset c₁) ⬝ᵥ
      B.K⁻¹ *ᵥ Refresh.restrict B.U (Y + B.offset c₂) = 0 := by
  have zero (c : h.Terminal) : Refresh.restrict B.U (B.offset c + B.offset c) = 0 :=
    funext fun _ => CharTwo.add_self_eq_zero _
  cases v with
  | full => rw [zero,zero_dotProduct]
  | @localize J X dx =>
    cases w with
    | full => rw [zero,Matrix.mulVec_zero,dotProduct_zero]
    | @localize K Y dy =>
      obtain ⟨C,sol⟩ := B.has_reply (Y + B.offset c₂)
      rw [B.solved_delta run sol (fun _ nz => (dy.local_mem nz).2),
        B.pairing_restrict (fun _ nz => (dx.local_mem nz).2)]
      exact dx.mixed dy (fun e => apart J rfl (congrArg some e.symm)) tie sol

end Version

theorem new_probe (c : h.Terminal) (X : SignalSpace n m) :
    Refresh.probe h.K0 B.U (h.stencil c) X =
      B.vector c + Refresh.restrict B.U (X + B.offset c) := by
  rw [B.probes]
  funext i
  simp only [Refresh.probe,Refresh.restrict,Pi.add_apply]
  exact (show ∀ a b c : Bit, a + b = a + c + (b + c) by decide) _ _ _

end Bag
end GMP.Panels.FrozenChart
