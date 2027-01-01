import RPack
import UNet

/-!
# Stored arrays and bounded address expressions

Stored arrays use one lookup per element. A view can be read at any
index supplied later, via a single expression of the index language.
The definition allows rows, columns and strides. It does not grant
constant access to arbitrary functions.
-/
set_option autoImplicit false
namespace SymbolicRank.Indexed
open Uniform

variable {E D Z I J X : Type}

abbrev vec [Ix I] (R : Image X) : Image (I → X) :=
  fun v d => ∀ i, R (v i) (d.atIdx (Ix.equiv i).val)

abbrev mat [Ix I] [Ix J] : Image (Matrix I J Slot) :=
  fun A d => ∀ i j, wire (A i j) (d.atIdx (Ix.equiv (i,j)).val)

abbrev net [Ix I] : Image (Network I) :=
  fun r => both (mat r.coeff) (both (vec wire r.out) (vec wire r.inp))

def VRead (γ : Env E) {I X : E → Type} [∀ w, Ix (I w)]
    (R : ∀ w, Image (X w)) (a : ∀ w, I w → X w) :=
  ∀ ⦃D : Type⦄ ⦃δ : Env D⦄ ⦃σ : D → E⦄, Pull γ δ σ →
    ∀ (i : ∀ w, I (σ w)), Index δ i → Reads δ (fun w => R (σ w) (a (σ w) (i w)))

abbrev V (γ : Env E) {I : E → Type} [∀ w, Ix (I w)] (a : ∀ w, I w → Slot) :=
  VRead γ (fun _ => wire) a

def M (γ : Env E) {I J : E → Type} [∀ w, Ix (I w)] [∀ w, Ix (J w)]
    (a : ∀ w, Matrix (I w) (J w) Slot) :=
  ∀ ⦃D : Type⦄ ⦃δ : Env D⦄ ⦃σ : D → E⦄, Pull γ δ σ →
    ∀ (i : ∀ w, I (σ w)) (j : ∀ w, J (σ w)), Index δ i → Index δ j →
      Wire δ (fun w => a (σ w) (i w) (j w))

structure N (γ : Env E) {I : E → Type} [∀ w, Ix (I w)] (a : ∀ w, Network (I w)) : Type 1 where
  coeff : M γ (fun w => (a w).coeff)
  out : V γ (fun w => (a w).out)
  inp : V γ (fun w => (a w).inp)

section
variable {γ : Env E} {δ : Env D} {σ : D → E}
    {I J X : E → Type} [∀ w, Ix (I w)] [∀ w, Ix (J w)]
    {a : ∀ w, I w → X w} {R : ∀ w, Image (X w)}
    {A : ∀ w, Matrix (I w) (J w) Slot} {r : ∀ w, Network (I w)}
    {i : ∀ w, I w} {j : ∀ w, J w}

def VRead.sub (h : VRead γ R a) (s : Pull γ δ σ) :
    VRead δ (I := fun i => I (σ i)) (X := fun i => X (σ i)) (fun i => R (σ i))
      (fun i => a (σ i)) :=
  fun {_ _ _} t => h (s.trans t)

def VRead.get (h : VRead γ R a) (hi : Index γ i) :
    Reads γ (fun w => R w (a w (i w))) :=
  h (.refl γ) i hi

def M.sub (h : M γ A) (s : Pull γ δ σ) : M δ (fun w => A (σ w)) :=
  fun {_ _ _} t => h (s.trans t)

def M.get (h : M γ A) (hi : Index γ i) (hj : Index γ j) :
    Wire γ (fun w => A w (i w) (j w)) := h (.refl γ) i j hi hj

def M.row (h : M γ A) (hi : Index γ i) :
    V γ (fun w => A w (i w)) :=
  fun {_ _ _} s _ hj => h s _ _ (hi.sub s) hj

def M.col (h : M γ A) (hj : Index γ j) :
    V γ (fun w i => A w i (j w)) :=
  fun {_ _ _} s _ hi => h s _ _ hi (hj.sub s)

def N.sub (h : N γ r) (s : Pull γ δ σ) : N δ (fun w => r (σ w)) :=
  ⟨h.coeff.sub s,h.out.sub s,h.inp.sub s⟩

def Reads.lookup {P : E → Word → Prop} {Q : E → Word → Prop} {b : E → ℕ}
    (h : Reads γ P) (hb : Num γ b) (spec : ∀ w d, P w d → Q w (d.atIdx (b w))) :
    Reads γ Q := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := hb
  refine ⟨.apply .get u v,fun w => ?_⟩
  rw [Term.eval,show v.eval (γ w) = .num (b w) from hv w]
  exact spec w _ (hu w)

def Reads.vec (h : Reads γ (fun w => Indexed.vec (R w) (a w))) : VRead γ R a := by
  intro D δ σ s i hi
  exact (h.sub s).lookup hi (fun w _ data => data (i w))

def Reads.mat (h : Reads γ (fun w => Indexed.mat (A w))) (hJ : Width γ J) :
    M γ A := by
  intro D δ σ s i j hi hj
  exact (h.sub s).lookup (hi.prod hj (hJ.sub s)) (fun w _ data => data (i w) (j w))

def Reads.net (h : Reads γ (fun w => Indexed.net (r w))) (hI : Width γ I) : N γ r :=
  ⟨h.left.mat (hI.prod Width.bool), h.right.left.vec, h.right.right.vec⟩

def Reads.vecZero (γ : Env E) (I : E → Type) [∀ w, Ix (I w)] :
    Reads γ (fun w => Indexed.vec wire (fun _ : I w => 0)) := by
  refine ⟨.empty,fun _ _ => ?_⟩
  simp [wire,Atom,Term.eval_empty,Word.atIdx,Word.data]

end
end SymbolicRank.Indexed
