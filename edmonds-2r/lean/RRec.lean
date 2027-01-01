import RArrays

/-!
# Realizing bounded loops

A fragment represents the prefix of an address computation up to
either an early answer or the next loop state. Only the finite body is
encoded. Its syntax cannot depend on the number of iterations.
-/
set_option autoImplicit false
namespace SymbolicRank.Indexed
open Uniform

variable {A B C E D : Type}

inductive Segment (T : Job A → Word → Prop) : Job A → Job Word → Prop
  | endAt {p w} (ok : T p w) : Segment T p (.ret w)
  | gate {op z y} {k : Slot → Job A} {l : Slot → Job Word}
      (go : ∀ a, Segment T (k a) (l a)) : Segment T (.gate op z y k) (.gate op z y l)
  | test {z} {k : Bool → Job A} {l : Bool → Job Word}
      (go : ∀ a, Segment T (k a) (l a)) : Segment T (.test z k) (.test z l)
  | advance {k : Unit → Job A} {l : Unit → Job Word}
      (go : ∀ a, Segment T (k a) (l a)) : Segment T (.advance k) (.advance l)

namespace Segment
variable {R : Image A} {T : Job B → Word → Prop} {a : Job A} {b : Job Word}

theorem bind {f : A → Job B} {g : Word → Job Word} (h : Same R a b)
    (k : ∀ x y, R x y → Segment T (f x) (g y)) : Segment T (a >>= f) (b >>= g) := by
  induction h with
  | ret hx => exact k _ _ hx
  | gate _ ih => exact .gate ih
  | test _ ih => exact .test ih
  | advance _ ih => exact .advance ih

theorem close {Q : Job A → Word → Prop} {g : Word → Job Word}
    (h : Segment Q a b) (k : ∀ x y, Q x y → Same R x (g y)) : Same R a (b >>= g) := by
  induction h with
  | endAt hx => exact k _ _ hx
  | gate _ ih => exact .gate ih
  | test _ ih => exact .test ih
  | advance _ ih => exact .advance ih
end Segment

def Resumes (R : Image A) (next : B → Job A) (S : Image B)
    (p : Job A) (d : Word) : Prop :=
  if d.fst.bool then ∃ x, p = pure x ∧ R x d.snd
  else ∃ y, p = next y ∧ S y d.snd

def Part (γ : Env E) {X Y : E → Type} (p : ∀ w, Job (X w))
    (R : ∀ w, Image (X w)) (next : ∀ w, Y w → Job (X w)) (S : ∀ w, Image (Y w)) :=
  {c : Cmd // ∀ w, Segment (Resumes (R w) (next w) (S w)) (p w) (c.erase (γ w))}

namespace Part
variable {γ : Env E} {X Y Z : E → Type}
    {p p' : ∀ w, Job (X w)} {R : ∀ w, Image (X w)} {next : ∀ w, Y w → Job (X w)}
    {S : ∀ w, Image (Y w)}

def congr (h : Part γ p R next S) (eq : ∀ w, p w = p' w) : Part γ p' R next S :=
  (funext eq : p = p') ▸ h

def done {x : ∀ w, X w} (h : Reads γ (fun i => R i (x i))) :
    Part γ (fun w => pure (x w)) R next S := by
  obtain ⟨a,ha⟩ := h
  exact ⟨.ret (.apply .pair (.lit 1) a),fun w => .endAt (by
    rw [Resumes,if_pos (by rfl)]
    exact ⟨_,rfl,ha w⟩)⟩

def more (y : ∀ w, Y w) (h : Reads γ (fun i => S i (y i))) :
    Part γ (fun w => next w (y w)) R next S := by
  obtain ⟨a,ha⟩ := h
  exact ⟨.ret (.apply .pair (.lit 0) a),fun w => .endAt (by
    rw [Resumes,if_neg (by show false ≠ true; decide)]
    exact ⟨_,rfl,ha w⟩)⟩

def bind {z : ∀ w, Job (Z w)} {Q : ∀ w, Image (Z w)}
    {f : ∀ w, Z w → Job (X w)} (h : Makes γ z Q)
    (k : ∀ {D : Type} {δ : Env D} {σ : D → E}, Pull γ δ σ →
      ∀ (x : ∀ j, Z (σ j)), Reads δ (fun j => Q (σ j) (x j)) →
        Part δ (fun j => f (σ j) (x j)) (fun j => R (σ j))
          (fun j => next (σ j)) (fun j => S (σ j))) :
    Part γ (fun i => z i >>= f i) R next S := by
  let D := Σ i, { a : Z i × Word // Q i a.1 a.2 }
  let δ : Env D := fun z => .pair (γ z.1) z.2.val.2
  have prev : Pull γ δ Sigma.fst := ⟨.apply .fst .arg .arg,fun _ => rfl⟩
  obtain ⟨b,hb⟩ := k prev (fun z => z.2.val.1) ⟨.apply .snd .arg .arg,fun z => z.2.property⟩
  obtain ⟨a,ha⟩ := h
  refine ⟨.bind a b,fun i => ?_⟩
  rw [Cmd.erase]
  apply Segment.bind (ha i)
  intro x y r
  exact hb ⟨i,⟨(x,y),r⟩⟩

def ifCases (b : E → Bool) (hb : Bit γ b)
    (yes : ∀ {D : Type} {δ : Env D} {σ : D → E}, Pull γ δ σ →
      (∀ j, b (σ j) = true) → Part δ (fun j => p (σ j)) (fun j => R (σ j))
        (fun j => next (σ j)) (fun j => S (σ j)))
    (no : ∀ {D : Type} {δ : Env D} {σ : D → E}, Pull γ δ σ →
      (∀ j, b (σ j) = false) → Part δ (fun j => p (σ j)) (fun j => R (σ j))
        (fun j => next (σ j)) (fun j => S (σ j))) :
    Part γ p R next S := by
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

end Part

def Begin (γ : Env E) {X Y : E → Type} (p : ∀ w, Job (X w))
    (R : ∀ w, Image (X w)) (next : ∀ w, Y w → Job (X w)) (S : ∀ w, Image (Y w)) :=
  {c : Cmd // ∀ w, ∃ q : Job (X w), p w = .advance (fun _ => q) ∧
    Segment (Resumes (R w) (next w) (S w)) q (c.erase (γ w))}

def Begin.start {γ : Env E} {X Y : E → Type} {p : ∀ w, Job (X w)}
    {R : ∀ w, Image (X w)} {next : ∀ w, Y w → Job (X w)} {S : ∀ w, Image (Y w)}
    (h : Part γ p R next S) :
    Begin γ (fun w => Job.visit >>= fun _ => p w) R next S := by
  obtain ⟨c,h⟩ := h
  exact ⟨c,fun w => ⟨_,rfl,h w⟩⟩

def Makes.loop {γ : Env E} {X : E → Type} {n : E → ℕ} {R : ∀ w, Image (X w)}
    {Y : E → ℕ → Type} (f : ∀ w k, Y w k → Job (X w)) (S : ∀ w k, Image (Y w k))
    (hn : Num γ n) (x : ∀ w, Y w (n w)) (hx : Reads γ (fun w => S w (n w) (x w)))
    (exitAt : ∀ {D : Type} {δ : Env D} {σ : D → E}, Pull γ δ σ →
      ∀ (a : ∀ i, Y (σ i) 0), Reads δ (fun i => S (σ i) 0 (a i)) →
        Makes δ (fun i => f (σ i) 0 (a i)) (fun i => R (σ i)))
    (body : ∀ {D : Type} {δ : Env D} {σ : D → E}, Pull γ δ σ →
      ∀ (k : D → ℕ), Num δ k →
      ∀ (a : ∀ i, Y (σ i) (k i+1)), Reads δ (fun i => S (σ i) (k i+1) (a i)) →
        Begin δ (fun i => f (σ i) (k i+1) (a i)) (fun i => R (σ i))
          (fun i => f (σ i) (k i)) (fun i => S (σ i) (k i))) :
    Makes γ (fun w => f w (n w) (x w)) R := by
  let D := Σ i, { a : Y i 0 × Word // S i 0 a.1 a.2 }
  let δ : Env D := fun z => .pair (γ z.1) z.2.val.2
  have e : Pull γ δ Sigma.fst := ⟨.apply .fst .arg .arg,fun _ => rfl⟩
  obtain ⟨l,hl⟩ := exitAt e (fun i => i.2.val.1) ⟨.apply .snd .arg .arg,fun i => i.2.property⟩
  let U := Σ i, Σ k, { a : Y i (k+1) × Word // S i (k+1) a.1 a.2 }
  let η : Env U := fun z => .pair (γ z.1) (.pair (.num z.2.1) z.2.2.val.2)
  have u : Pull γ η Sigma.fst := ⟨.apply .fst .arg .arg,fun _ => rfl⟩
  let snd : Term := .apply .snd .arg .arg
  obtain ⟨b,hb⟩ := body u (fun i => i.2.1) ⟨.apply .fst snd snd,fun _ => rfl⟩
    (fun i => i.2.2.val.1) ⟨.apply .snd snd snd,fun i => i.2.2.property⟩
  obtain ⟨c,hc⟩ := hn
  obtain ⟨s,hs⟩ := hx
  refine ⟨.loop c s b l,fun w => ?_⟩
  rw [Cmd.erase,show c.eval (γ w) = .num (n w) from hc w]
  suffices h : ∀ (k : ℕ) (y : Y w k) (d : Word), S w k y d →
      Same (R w) (f w k y) (Cmd.unroll b.erase l.erase (γ w) k d) from h _ _ _ (hs w)
  intro k
  induction k with
  | zero =>
    intro y d v
    exact hl ⟨w,⟨(y,d),v⟩⟩
  | succ k ih =>
    intro y d v
    obtain ⟨q,peq,seg⟩ := hb ⟨w,k,⟨(y,d),v⟩⟩
    change f w (k+1) y = _ at peq
    rw [peq,Cmd.unroll]
    refine .advance (fun _ => ?_)
    apply seg.close
    intro z out res
    rw [Resumes] at res
    split at res
    · rename_i yes
      obtain ⟨a,rfl,h⟩ := res
      rw [if_pos yes]
      exact .ret h
    · rename_i no
      obtain ⟨a,rfl,h⟩ := res
      rw [if_neg no]
      exact ih _ _ h

end SymbolicRank.Indexed
