import RCore

/-!
# Uniform realization of typed address programs

A single expression or command must work simultaneously for every
member of a family. A family can range over all matrix shapes. In the
bind rule the new variable ranges over every represented result of
the first call. This prevents choosing a new program after seeing an
index, the input dimensions or a test result.
-/
set_option autoImplicit false
namespace SymbolicRank.Indexed
open Uniform

abbrev Image (α : Type) := α → Word → Prop
abbrev Env (E : Type) := E → Word

variable {E D U A B C : Type}

inductive Same (R : Image A) : Job A → Job Word → Prop
  | ret {x w} (ok : R x w) : Same R (.ret x) (.ret w)
  | gate {op z y} {k : Slot → Job A} {l : Slot → Job Word}
      (go : ∀ a, Same R (k a) (l a)) : Same R (.gate op z y k) (.gate op z y l)
  | test {z} {k : Bool → Job A} {l : Bool → Job Word}
      (go : ∀ a, Same R (k a) (l a)) : Same R (.test z k) (.test z l)
  | advance {k : Unit → Job A} {l : Unit → Job Word}
      (go : ∀ a, Same R (k a) (l a)) : Same R (.advance k) (.advance l)

namespace Same
variable {R : Image A} {Q : Image B} {a : Job A} {b : Job Word}

theorem bind {f : A → Job B} {g : Word → Job Word} (h : Same R a b)
    (k : ∀ x y, R x y → Same Q (f x) (g y)) : Same Q (a >>= f) (b >>= g) := by
  induction h with
  | ret hx => exact k _ _ hx
  | gate _ ih => exact .gate ih
  | test _ ih => exact .test ih
  | advance _ ih => exact .advance ih

theorem run {F : Type} [Field F] [Height F] [DecidableEq F]
    (h : Same R a b) (s : Tape F) :
    R (a.run s).val (b.run s).val ∧ (b.run s).tape = (a.run s).tape ∧
    (b.run s).cost = (a.run s).cost ∧ (b.run s).peak = (a.run s).peak ∧
    ((b.run s).safe ↔ (a.run s).safe) := by
  induction h generalizing s with
  | ret hx => exact ⟨hx,rfl,rfl,rfl,Iff.rfl⟩
  | gate _ ih | test _ ih | advance _ ih =>
    simp only [Job.run,Outcome.before]
    exact ⟨(ih _ _).1,(ih _ _).2.1,congrArg (_+·) (ih _ _).2.2.1,
      congrArg (max _) (ih _ _).2.2.2.1,and_congr_right (fun _ => (ih _ _).2.2.2.2)⟩
end Same

def Reads (γ : Env E) (P : E → Word → Prop) : Type :=
  {t : Term // ∀ w, P w (t.eval (γ w))}

abbrev Atom (x : Word) (d : Word) := d = x
abbrev Simple (γ : Env E) (v : E → Word) := Reads γ (fun i => Atom (v i))

def Makes (γ : Env E) {X : E → Type} (p : ∀ e, Job (X e)) (R : ∀ e, Image (X e)) : Type :=
  {c : Cmd // ∀ w, Same (R w) (p w) (c.erase (γ w))}

variable {γ : Env E} {δ : Env D} {η : Env U}
    {u v : E → Word} {P Q : E → Word → Prop} {σ : D → E} {τ : U → D}

def Pull (γ : Env E) (δ : Env D) (σ : D → E) := Simple δ (fun i => γ (σ i))

def Reads.sub (h : Reads γ P) (s : Pull γ δ σ) : Reads δ (fun i => P (σ i)) := by
  obtain ⟨a,h⟩ := h
  obtain ⟨b,s⟩ := s
  refine ⟨a.compose b,fun w => ?_⟩
  rw [Term.eval,show b.eval (δ w) = γ (σ w) from s w]
  exact h _

def Pull.trans (s : Pull γ δ σ) (t : Pull δ η τ) : Pull γ η (fun i => σ (τ i)) :=
  Reads.sub (P := fun i => Atom (γ (σ i))) (σ := τ) s t

def Pull.refl (γ : Env E) : Pull γ γ id := ⟨.arg, fun _ => rfl⟩

def Reads.weaken (h : Reads γ P) (f : ∀ i w, P i w → Q i w) : Reads γ Q := by
  obtain ⟨a,h⟩ := h
  exact ⟨a,fun i => f i _ (h i)⟩

def Simple.sub (h : Simple γ v) (s : Pull γ δ σ) : Simple δ (fun i => v (σ i)) :=
  Reads.sub (P := fun i => Atom (v i)) (σ := σ) h s

def Simple.congr (h : Simple γ u) (he : ∀ i, u i = v i) : Simple γ v :=
  (funext he : u = v) ▸ h

def Simple.ap (op : Prim) (a : Simple γ u) (b : Simple γ v) :
    Simple γ (fun w => op.compute (u w) (v w)) := by
  obtain ⟨a,ha⟩ := a
  obtain ⟨b,hb⟩ := b
  refine ⟨.apply op a b,fun w => ?_⟩
  exact congrArg₂ op.compute (ha w) (hb w)

def Reads.fst (h : Reads γ (fun w d => P w d.fst ∧ Q w d.snd)) : Reads γ P := by
  obtain ⟨a,h⟩ := h
  exact ⟨.apply .fst a .arg,fun w => (h w).1⟩

def Reads.snd (h : Reads γ (fun w d => P w d.fst ∧ Q w d.snd)) : Reads γ Q := by
  obtain ⟨a,h⟩ := h
  exact ⟨.apply .snd a .arg,fun w => (h w).2⟩

def Reads.pair (a : Reads γ P) (b : Reads γ Q) :
    Reads γ (fun w d => P w d.fst ∧ Q w d.snd) := by
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,hy⟩ := b
  exact ⟨.apply .pair x y,fun w => ⟨hx w,hy w⟩⟩

variable {X Y : E → Type} {p p' : ∀ w, Job (X w)} {R S : ∀ w, Image (X w)}

def Makes.sub (h : Makes γ p R) (s : Pull γ δ σ) :
    Makes δ (fun i => p (σ i)) (fun i => R (σ i)) := by
  obtain ⟨c,h⟩ := h
  obtain ⟨a,s⟩ := s
  refine ⟨.call a c,fun i => ?_⟩
  rw [Cmd.erase,show a.eval (δ i) = γ (σ i) from s i]
  exact h _

def Makes.congr (h : Makes γ p R) (eq : ∀ w, p w = p' w) :
    Makes γ p' R := (funext eq : p = p') ▸ h

def Makes.weaken (h : Makes γ p R) (f : ∀ w x v, R w x v → S w x v) :
    Makes γ p S := by
  obtain ⟨c,h⟩ := h
  refine ⟨c,fun w => ?_⟩
  have r := h w
  generalize p w = m, c.erase (γ w) = n at r ⊢
  induction r with
  | ret a => exact .ret (f _ _ _ a)
  | gate _ ih => exact .gate ih
  | test _ ih => exact .test ih
  | advance _ ih => exact .advance ih

def Makes.pure {x : ∀ w, X w} (h : Reads γ (fun i => R i (x i))) :
    Makes γ (fun w => pure (x w)) R := by
  obtain ⟨a,h⟩ := h
  exact ⟨.ret a,fun i => .ret (h i)⟩

def Makes.bind {f : ∀ w, X w → Job (Y w)} {T : ∀ w, Image (Y w)}
    (h : Makes γ p R)
    (k : ∀ {Z : Type} {ζ : Env Z} {ρ : Z → E}, Pull γ ζ ρ →
      ∀ (x : ∀ j, X (ρ j)), Reads ζ (fun j => R (ρ j) (x j)) →
        Makes ζ (fun j => f (ρ j) (x j)) (fun j => T (ρ j))) :
    Makes γ (fun i => p i >>= f i) T := by
  let Z := Σ i, { a : X i × Word // R i a.1 a.2 }
  let ζ : Env Z := fun z => .pair (γ z.1) z.2.val.2
  have prev : Pull γ ζ Sigma.fst := ⟨.apply .fst .arg .arg,fun _ => rfl⟩
  obtain ⟨b,hb⟩ := k prev (fun z => z.2.val.1) ⟨.apply .snd .arg .arg,fun z => z.2.property⟩
  obtain ⟨a,ha⟩ := h
  refine ⟨.bind a b,fun i => ?_⟩
  rw [Cmd.erase]
  apply (ha i).bind
  intro x y r
  exact hb ⟨i,⟨(x,y),r⟩⟩

def Makes.ifCases (b : E → Bool) (hb : Simple γ (fun w => .flag (b w)))
    (yes : ∀ {Z : Type} {ζ : Env Z} {ρ : Z → E}, Pull γ ζ ρ →
      (∀ j, b (ρ j) = true) → Makes ζ (fun j => p (ρ j)) (fun j => R (ρ j)))
    (no : ∀ {Z : Type} {ζ : Env Z} {ρ : Z → E}, Pull γ ζ ρ →
      (∀ j, b (ρ j) = false) → Makes ζ (fun j => p (ρ j)) (fun j => R (ρ j))) :
    Makes γ p R := by
  have under (v : Bool) : Pull γ (fun j : {i // b i = v} => γ j.val) Subtype.val :=
    ⟨.arg,fun _ => rfl⟩
  obtain ⟨t,ht⟩ := hb
  obtain ⟨a,ha⟩ := yes (under true) (fun j => j.property)
  obtain ⟨c,hc⟩ := no (under false) (fun j => j.property)
  refine ⟨.branch t a c,fun w => ?_⟩
  rw [Cmd.erase,show t.eval (γ w) = .flag (b w) from ht w,Word.bool_flag]
  cases eq : b w
  · exact hc ⟨w,eq⟩
  · exact ha ⟨w,eq⟩

end SymbolicRank.Indexed
