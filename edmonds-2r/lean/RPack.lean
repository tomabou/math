import RValues

/-! # Tagged data, conditional expressions and early returns -/
set_option autoImplicit false
namespace SymbolicRank.Indexed
open Uniform
variable {A B E D : Type}

abbrev both (P Q : Word → Prop) := fun d : Word => P d.fst ∧ Q d.snd

def Reads.left {γ : Env E} {P Q : E → Word → Prop}
    (h : Reads γ (fun w => both (P w) (Q w))) : Reads γ P :=
  Reads.fst (Q := Q) h

def Reads.right {γ : Env E} {P Q : E → Word → Prop}
    (h : Reads γ (fun w => both (P w) (Q w))) : Reads γ Q :=
  Reads.snd (P := P) h

def Reads.join {γ : Env E} {P Q : E → Word → Prop}
    (h : Reads γ P) (k : Reads γ Q) : Reads γ (fun w => both (P w) (Q w)) :=
  Reads.pair h k

abbrev pair (R : Image A) (S : Image B) : Image (A × B) :=
  fun x => both (R x.1) (S x.2)

def opt (R : Image A) : Image (Option A) :=
  fun x d => d.fst.bool = x.isSome ∧ ∀ a, x = some a → R a d.snd

def either (R : Image A) (S : Image B) : Image (A ⊕ B) :=
  fun x d => match x with
    | .inl a => d.fst.bool = false ∧ R a d.snd
    | .inr b => d.fst.bool = true ∧ S b d.snd

variable {γ : Env E} {δ : Env D} {σ : D → E}
    {X Y : E → Type} {R : ∀ w, Image (X w)} {S : ∀ w, Image (Y w)}
    {x : ∀ w, X w} {y : ∀ w, Y w}

def Reads.any (γ : Env E) : Reads γ (fun _ _ => True) :=
  ⟨.arg,fun _ => trivial⟩

def Reads.bit_of {v : E → Bool} (h : Reads γ (fun w d => d.bool = v w)) :
    Bit γ v := by
  obtain ⟨a,ha⟩ := h
  refine ⟨.apply .land a a, fun w => ?_⟩
  change Word.flag ((a.eval (γ w)).bool && (a.eval (γ w)).bool) = .flag (v w)
  rw [ha,Bool.and_self]

def Reads.some (h : Reads γ (fun i => R i (x i))) :
    Reads γ (fun i => opt (R i) (some (x i))) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨.apply .pair (.lit 1) a,fun i => ⟨rfl,?_⟩⟩
  rintro _ e
  cases e
  exact ha i

def Reads.none : Reads γ (fun i => opt (R i) none) :=
  ⟨.apply .pair (.lit 0) .arg,fun _ => ⟨rfl,by simp⟩⟩

def Reads.inl (h : Reads γ (fun i => R i (x i))) :
    Reads γ (fun i => either (R i) (S i) (.inl (x i))) := by
  obtain ⟨a,ha⟩ := h
  exact ⟨.apply .pair (.lit 0) a,fun i => ⟨rfl,ha i⟩⟩

def Reads.inr (h : Reads γ (fun i => S i (y i))) :
    Reads γ (fun i => either (R i) (S i) (.inr (y i))) := by
  obtain ⟨a,ha⟩ := h
  exact ⟨.apply .pair (.lit 1) a,fun i => ⟨rfl,ha i⟩⟩

def Reads.isSome {v : ∀ w, Option (X w)} (h : Reads γ (fun i => opt (R i) (v i))) :
    Bit γ (fun i => (v i).isSome) := by
  obtain ⟨a,ha⟩ := h
  exact Reads.bit_of ⟨.apply .fst a .arg,fun i => (ha i).1⟩

def Reads.isNone {v : ∀ w, Option (X w)} (h : Reads γ (fun i => opt (R i) (v i))) :
    Bit γ (fun i => (v i).isNone) := by
  refine (Bit.not h.isSome).congr ?_
  intro i
  change Word.flag (!(v i).isSome) = Word.flag (v i).isNone
  cases v i <;> rfl

def Reads.getD {v : ∀ w, Option (X w)} (h : Reads γ (fun i => opt (R i) (v i)))
    (d : Reads γ (fun i => R i (x i))) :
    Reads γ (fun i => R i ((v i).getD (x i))) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := d
  refine ⟨.select (.apply .fst a .arg) (.apply .snd a .arg) b,fun i => ?_⟩
  rw [Term.eval]
  change R i _ (if (a.eval (γ i)).fst.bool then (a.eval (γ i)).snd else b.eval (γ i))
  rw [(ha i).1]
  cases e : v i with
  | none => exact hb _
  | some v => exact (ha i).2 _ e

namespace Makes
variable {p : ∀ w, Job (Y w)}

def option {v : ∀ w, Option (X w)} (h : Reads γ (fun i => opt (R i) (v i)))
    (no : ∀ {Z : Type} {ζ : Env Z} {ρ : Z → E}, Pull γ ζ ρ →
      (∀ j, v (ρ j) = none) → Makes ζ (fun j => p (ρ j)) (fun j => S (ρ j)))
    (yes : ∀ {Z : Type} {ζ : Env Z} {ρ : Z → E}, Pull γ ζ ρ →
      ∀ (y : ∀ j, X (ρ j)), (∀ j, v (ρ j) = some (y j)) →
        Reads ζ (fun j => R (ρ j) (y j)) →
        Makes ζ (fun j => p (ρ j)) (fun j => S (ρ j))) :
    Makes γ p S := by
  refine ifCases _ h.isSome ?_ ?_
  · intro Z ζ ρ l e
    let y := fun j => (v (ρ j)).get (e j)
    have hy : ∀ j, v (ρ j) = some (y j) := fun _ => (Option.some_get _).symm
    refine yes l y hy ?_
    obtain ⟨t,ht⟩ := h.sub l
    exact ⟨.apply .snd t .arg,fun j => (ht j).2 _ (hy j)⟩
  · intro Z ζ ρ l e
    exact no l (fun j => by simpa using e j)

end Makes
end SymbolicRank.Indexed
