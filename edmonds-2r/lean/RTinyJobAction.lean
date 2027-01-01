import RUnpack
import RTinyJobFlags
import UTinySolve

/-!
# Encoding intermediate answers of the active solver

A round may stop with a sparse point. Its address is the index of
the successful five-piece tuple, sufficient to recover any coordinate
with a bounded expression. A line shift is already an array. After
adding the cumulative centre, either successful result is an array.
Thus no implicit array copy is used at a return or at a loop boundary.
-/
set_option autoImplicit false
namespace SymbolicRank.Indexed
open Uniform Uniform.ShortProbe

namespace TinyAction
variable {I : Type}

/-- A sparse vector is represented by the address of the tuple that generated it. -/
def sparse [Ix I] [DecidableEq I] (G : Fin 42 → Slot) : Image (I → Slot) :=
  fun v d => ∃ a : Five I, idx a d ∧ v = vector 0 G (quint a)

def shifts : Action I → Bool
  | .shift _ => true
  | _ => false

def payload : Action I → Option (I → Slot)
  | .absent => none
  | .hit v | .shift v => some v

abbrev stamp [Ix I] (H : Image (I → Slot)) : Image (Action I) :=
  fun a => both (bit (shifts a)) (opt (if shifts a then vec wire else H) (payload a))

theorem absent {a : Action I} (e : payload a = none) : a = .absent := by
  cases a <;> simp_all [payload]

theorem hit {a : Action I} {v : I → Slot} (s : shifts a = false)
    (e : payload a = some v) : a = .hit v := by
  cases a <;> simp_all [payload,shifts]

theorem shift {a : Action I} {v : I → Slot} (s : shifts a = true)
    (e : payload a = some v) : a = .shift v := by
  cases a <;> simp_all [payload,shifts]

end TinyAction

open TinyAction
variable {E : Type} {γ : Env E} {I : E → Type} [∀ w, Ix (I w)]
    {a : ∀ w, Action (I w)} {v : ∀ w, I w → Slot} {H : ∀ w, Image (I w → Slot)}

def Reads.absentAction (γ : Env E) (H : ∀ w, Image (I w → Slot)) :
    Reads γ (fun w => stamp (H w) .absent) :=
  (Bit.const false).join Reads.none

def Reads.hitAction (h : Reads γ (fun w => H w (v w))) :
    Reads γ (fun w => stamp (H w) (.hit (v w))) :=
  (Bit.const false).join (Reads.some h)

def Reads.shiftAction (h : Reads γ (fun w => Indexed.vec wire (v w))) :
    Reads γ (fun w => stamp (H w) (.shift (v w))) :=
  (Bit.const true).join (Reads.some h)

def Reads.sparse [∀ w, DecidableEq (I w)] {x : ∀ w, Five (I w)}
    (hx : Index γ x) (G : E → Fin 42 → Slot) :
    Reads γ (fun w => TinyAction.sparse (G w) (vector 0 (G w) (quint (x w)))) :=
  hx.weaken (fun w _ h => ⟨x w,h,rfl⟩)

def Reads.sparseView [∀ w, DecidableEq (I w)] {G : E → Fin 42 → Slot}
    (hv : Reads γ (fun w => TinyAction.sparse (G w) (v w)))
    (hI : Width γ I) (hg : V γ G) : V γ v := by
  intro D δ σ s i hi
  refine Reads.unpack (X := fun w => Five (I (σ w))) (R := fun _ => idx)
    (Q := fun w x => v (σ w) = vector 0 (G (σ w)) (quint x)) (hv.sub s) ?_
  intro T ε τ t x code eq
  have p := s.trans t
  simp only [eq]
  exact ((Index.quint code (hI.sub p)).vector (hg.sub p)).get (hi.sub t)

def Makes.action {Y : E → Type} {p : ∀ w, Job (Y w)} {S : ∀ w, Image (Y w)}
    (h : Reads γ (fun w => stamp (H w) (a w)))
    (none : ∀ {D : Type} {δ : Env D} {σ : D → E}, Pull γ δ σ →
      (∀ j, a (σ j) = .absent) → Makes δ (fun j => p (σ j)) (fun j => S (σ j)))
    (yes : ∀ {D : Type} {δ : Env D} {σ : D → E}, Pull γ δ σ →
      ∀ (x : ∀ j, I (σ j) → Slot), (∀ j, a (σ j) = .hit (x j)) →
        Reads δ (fun j => H (σ j) (x j)) → Makes δ (fun j => p (σ j)) (fun j => S (σ j)))
    (more : ∀ {D : Type} {δ : Env D} {σ : D → E}, Pull γ δ σ →
      ∀ (x : ∀ j, I (σ j) → Slot), (∀ j, a (σ j) = .shift (x j)) →
        Reads δ (fun j => vec wire (x j)) → Makes δ (fun j => p (σ j)) (fun j => S (σ j))) :
    Makes γ p S := by
  have tag : Bit γ (fun w => shifts (a w)) := h.left
  refine option (v := fun w => payload (a w))
    (R := fun w => if shifts (a w) then vec wire else H w) h.right ?_ ?_
  · intro D δ σ s e
    exact none s (fun j => TinyAction.absent (e j))
  · intro D δ σ s x e hx
    refine ifCases _ (tag.sub s) ?_ ?_
    · intro Z ζ ρ t sh
      refine more (s.trans t) (fun j => x (ρ j))
        (fun j => TinyAction.shift (sh j) (e (ρ j))) ?_
      simpa only [sh,if_true] using hx.sub t
    · intro Z ζ ρ t sh
      refine yes (s.trans t) (fun j => x (ρ j))
        (fun j => TinyAction.hit (sh j) (e (ρ j))) ?_
      simpa only [sh,Bool.false_eq_true,if_false] using hx.sub t

end SymbolicRank.Indexed
