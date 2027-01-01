import RReal
import UIx

/-! # Elementary expressions and field commands -/
set_option autoImplicit false
namespace SymbolicRank.Indexed
open Uniform

abbrev Num {E : Type} (γ : Env E) (x : E → ℕ) := Simple γ (fun i => .num (x i))
abbrev Bit {E : Type} (γ : Env E) (x : E → Bool) := Simple γ (fun i => .flag (x i))
abbrev Wire {E : Type} (γ : Env E) (x : E → Slot) := Simple γ (fun i => .wire (x i))
abbrev number : Image ℕ := fun n => Atom (.num n)
abbrev bit : Image Bool := fun b => Atom (.flag b)
abbrev wire : Image Slot := fun a => Atom (.wire a)
abbrev idx {I : Type} [Ix I] : Image I := fun i => number (Ix.equiv i).val
abbrev Index {E : Type} (γ : Env E) {I : E → Type} [∀ i, Ix (I i)]
    (x : ∀ i, I i) := Num γ (fun i => (Ix.equiv (x i)).val)
abbrev Width {E : Type} (γ : Env E) (I : E → Type) [∀ i, Ix (I i)] :=
  Num γ (fun i => Ix.size (I i))

variable {E D : Type} {γ : Env E} {δ : Env D} {σ : D → E}
    {a b : E → ℕ} {x y : E → Slot} {p q : E → Bool}
    {I J : E → Type} [∀ w, Ix (I w)] [∀ w, Ix (J w)]

def Num.sub (h : Num γ a) (s : Pull γ δ σ) : Num δ (fun i => a (σ i)) :=
  Simple.sub (σ := σ) h s
def Bit.sub (h : Bit γ p) (s : Pull γ δ σ) : Bit δ (fun i => p (σ i)) :=
  Simple.sub (σ := σ) h s
def Wire.sub (h : Wire γ x) (s : Pull γ δ σ) : Wire δ (fun i => x (σ i)) :=
  Simple.sub (σ := σ) h s

def Num.lit (n : ℕ) (hn : n < 128 := by decide) : Num γ (fun _ => n) :=
  ⟨.lit ⟨n,hn⟩,fun _ => rfl⟩

def Bit.const (c : Bool) : Bit γ (fun _ => c) :=
  ⟨.lit ⟨c.toNat,by cases c <;> decide⟩,fun _ => rfl⟩

def Wire.zero : Wire γ (fun _ => 0) := ⟨.zero,fun _ => rfl⟩
def Wire.one : Wire γ (fun _ => 1) := ⟨.one,fun _ => rfl⟩

def Num.add (ha : Num γ a) (hb : Num γ b) : Num γ (fun i => a i + b i) :=
  Simple.ap .add ha hb
def Num.succ (ha : Num γ a) : Num γ (fun i => a i + 1) := ha.add (Num.lit 1)
def Num.minus (ha : Num γ a) (hb : Num γ b) : Num γ (fun i => a i - b i) :=
  Simple.ap .sub ha hb
def Num.mul (ha : Num γ a) (hb : Num γ b) : Num γ (fun i => a i * b i) :=
  Simple.ap .mul ha hb
def Num.quot (ha : Num γ a) (hb : Num γ b) : Num γ (fun i => a i / b i) :=
  Simple.ap .quot ha hb
def Num.rem (ha : Num γ a) (hb : Num γ b) : Num γ (fun i => a i % b i) :=
  Simple.ap .rem ha hb
def Num.eq (ha : Num γ a) (hb : Num γ b) : Bit γ (fun i => decide (a i = b i)) :=
  Simple.ap .eq ha hb
def Num.lt (ha : Num γ a) (hb : Num γ b) : Bit γ (fun i => decide (a i < b i)) :=
  Simple.ap .lt ha hb
def Num.cell (ha : Num γ a) : Wire γ (fun i => .cell (a i)) :=
  Simple.ap .cell ha ha

def Num.pow (ha : Num γ a) (k : ℕ) : Num γ (fun i => a i ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using (Num.lit (γ := γ) 1)
  | succ k ih =>
    have h := ih.mul ha
    simpa only [pow_succ] using h

def Bit.and (hp : Bit γ p) (hq : Bit γ q) : Bit γ (fun i => p i && q i) := by
  refine (Simple.ap .land hp hq).congr ?_
  intro i
  simp [Prim.compute]
def Bit.or (hp : Bit γ p) (hq : Bit γ q) : Bit γ (fun i => p i || q i) := by
  refine (Simple.ap .lor hp hq).congr ?_
  intro i
  simp [Prim.compute]
def Bit.not (hp : Bit γ p) : Bit γ (fun i => !p i) := by
  refine (Simple.ap .lnot hp hp).congr ?_
  intro i
  simp [Prim.compute]

def Bit.ite {X : E → Type} {R : ∀ w, Image (X w)} {v u : ∀ w, X w}
    (hp : Bit γ p) (hv : Reads γ (fun w => R w (v w))) (hu : Reads γ (fun w => R w (u w))) :
    Reads γ (fun w => R w (if p w then v w else u w)) := by
  obtain ⟨a,h⟩ := hp
  obtain ⟨b,hb⟩ := hv
  obtain ⟨c,hc⟩ := hu
  refine ⟨.select a b c,fun w => ?_⟩
  rw [Term.eval,show a.eval (γ w) = .flag (p w) from h w,Word.bool_flag]
  split
  · exact hb w
  · exact hc w

def Wire.choose (hp : Bit γ p) (hx : Wire γ x) (hy : Wire γ y) :
    Wire γ (fun i => if p i then x i else y i) :=
  hp.ite (R := fun _ => wire) hx hy

def Num.choose (hp : Bit γ p) (ha : Num γ a) (hb : Num γ b) :
    Num γ (fun i => if p i then a i else b i) :=
  hp.ite (R := fun _ => number) ha hb

def Width.sub (h : Width γ I) (s : Pull γ δ σ) : Width δ (fun i => I (σ i)) :=
  Num.sub (σ := σ) h s

def Index.sub {z : ∀ i, I i} (h : Index γ z) (s : Pull γ δ σ) :
    Index δ (I := fun i => I (σ i)) (fun i => z (σ i)) :=
  Num.sub (σ := σ) h s

def Width.prod (h : Width γ I) (k : Width γ J) :
    Width γ (fun i => I i × J i) := Num.mul h k

def Width.sum (h : Width γ I) (k : Width γ J) :
    Width γ (fun i => I i ⊕ J i) := Num.add h k

def Width.bool : Width γ (fun _ => Bool) := Num.lit 2

def Index.prod {i : ∀ w, I w} {j : ∀ w, J w} (hi : Index γ i) (hj : Index γ j)
    (h : Width γ J) : Index γ (I := fun w => I w × J w) (fun w => (i w,j w)) := by
  exact Num.add hj (Num.mul h hi)

def Index.fst {v : ∀ w, I w × J w} (hv : Index γ v) (h : Width γ J) :
    Index γ (fun w => (v w).1) := by
  refine (Num.quot hv h).congr ?_
  intro w
  have eq := congrArg Prod.fst ((Ix.equiv (I := I w × J w)).symm_apply_apply (v w))
  change (Ix.equiv (I := I w)).symm
    ⟨(Ix.equiv (v w)).val / Ix.size (J w),_⟩ = (v w).1 at eq
  have e := (Ix.equiv (I := I w)).symm_apply_eq.mp eq
  exact congrArg Word.num (congrArg Fin.val e)

def Index.snd {v : ∀ w, I w × J w} (hv : Index γ v) (h : Width γ J) :
    Index γ (fun w => (v w).2) := by
  refine (Num.rem hv h).congr ?_
  intro w
  have eq := congrArg Prod.snd ((Ix.equiv (I := I w × J w)).symm_apply_apply (v w))
  change (Ix.equiv (I := J w)).symm
    ⟨(Ix.equiv (v w)).val % Ix.size (J w),_⟩ = (v w).2 at eq
  have e := (Ix.equiv (I := J w)).symm_apply_eq.mp eq
  exact congrArg Word.num (congrArg Fin.val e)

def Index.eq [∀ i, DecidableEq (I i)] {x y : ∀ w, I w} (hx : Index γ x) (hy : Index γ y) :
    Bit γ (fun w => decide (x w = y w)) := by
  refine (Num.eq hx hy).congr ?_
  intro i
  simp only [Fin.val_inj,EmbeddingLike.apply_eq_iff_eq]

namespace Makes
def gate (op : Gate) (hx : Wire γ x) (hy : Wire γ y) :
    Makes γ (fun i => Job.gate op (x i) (y i) Job.ret) (fun _ => wire) := by
  obtain ⟨a,h⟩ := hx
  obtain ⟨b,k⟩ := hy
  refine ⟨.gate op a b,fun w => ?_⟩
  rw [Cmd.erase,show a.eval (γ w) = .wire (x w) from h w,
    show b.eval (γ w) = .wire (y w) from k w]
  exact .gate (fun _ => .ret rfl)

def add (hx : Wire γ x) (hy : Wire γ y) :
    Makes γ (fun i => Job.add (x i) (y i)) (fun _ => wire) := gate .add hx hy
def subGate (hx : Wire γ x) (hy : Wire γ y) :
    Makes γ (fun i => Job.sub (x i) (y i)) (fun _ => wire) := gate .sub hx hy
def mul (hx : Wire γ x) (hy : Wire γ y) :
    Makes γ (fun i => Job.mul (x i) (y i)) (fun _ => wire) := gate .mul hx hy
def div (hx : Wire γ x) (hy : Wire γ y) :
    Makes γ (fun i => Job.div (x i) (y i)) (fun _ => wire) := gate .div hx hy
def neg (hx : Wire γ x) :
    Makes γ (fun i => Job.neg (x i)) (fun _ => wire) := subGate Wire.zero hx
def isZero (hx : Wire γ x) :
    Makes γ (fun i => Job.isZero (x i)) (fun _ => bit) := by
  obtain ⟨a,h⟩ := hx
  refine ⟨.test a,fun w => ?_⟩
  rw [Cmd.erase,show a.eval (γ w) = .wire (x w) from h w]
  exact .test (fun _ => .ret rfl)
def nz (hx : Wire γ x) : Makes γ (fun i => Job.nz (x i)) (fun _ => bit) := by
  change Makes γ (fun i => Job.isZero (x i) >>= fun z => Pure.pure (!z)) _
  refine (isZero hx).bind ?_
  intro D δ σ _ z h
  exact Makes.pure (Bit.not (p := z) h)

def visit (γ : Env E) :
    Makes γ (fun _ => Job.visit) (fun _ _ _ => True) :=
  ⟨.visit,fun _ => .advance (fun _ => .ret trivial)⟩
end Makes
end SymbolicRank.Indexed
