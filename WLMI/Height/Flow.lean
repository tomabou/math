import WLMI.Random.JetFold

/-! # Invariants on the actual tapes of the two recursive loop combinators -/
noncomputable section
namespace WLMI.Height.Flow
open WLMI.Model WLMI.LV

variable {K X Y Z D : Type} [Field K] [DecidableEq K] {a b : ℕ}

/-- Return value on one specific tape. -/
def out (p : Jet K X Y) (x : X) (v : p.Space) := (p.run x v).1

theorem link (p : Jet K X Y) (q : Jet K Y Z) (x : X) (v : (p.link q).Space) :
    out (p.link q) x v = out q (out p x v.1) v.2 :=
  by have h := congrArg Prod.fst (p.link_run q x v.1 v.2); exact h

theorem input {f : X → Y} (B : Build K f a) (p : Jet K Y Z) (x : X)
    (v : (p.input B).Space) : out (p.input B) x v = out p (f x) v :=
  by have h := congrArg Prod.fst (Jet.input_run B p x v); exact h

theorem carry (p : Jet K X Y) (x : X) (v : p.carry.Space) :
    out p.carry x v = (x,out p x v) := rfl

theorem post {f : Y → Z} (B : Build K f a) (p : Jet K X Y) (x : X)
    (v : (p.applyB B).Space) : out (p.applyB B) x v = f (out p x v) :=
  (B.spec _).1

theorem plain {f : X → Y} (B : Build K f a) (x : X) (v : (Jet.plain B).Space) :
    out (Jet.plain B) x v = f x := (B.spec x).1

theorem branch {c : X → Bool} (B : Build K c a) (p q : Jet K X Y) (x : X)
    (v : (Jet.branch B p q).Space) :
    out (Jet.branch B p q) x v = if c x then out p x v.1 else out q x v.2 := by
  cases he : c x <;>
    simp only [out,Jet.branch,Jet.run,Cmd.run,Atom.ticks,addCost,(B.spec x).1,he,
      Bool.false_eq_true,ite_false,ite_true]

def Maps (p : Jet K X Y) (I : X → Prop) (J : Y → Prop) :=
  ∀ x, I x → ∀ v : p.Space, J (out p x v)

theorem Maps.link {p : Jet K X Y} {q : Jet K Y Z} {I : X → Prop} {J : Y → Prop}
    {H : Z → Prop} (hp : Maps p I J) (hq : Maps q J H) : Maps (p.link q) I H := by
  intro x hx v
  rw [Flow.link]
  exact hq _ (hp x hx _) _

theorem Maps.branch {c : X → Bool} (B : Build K c a) {p q : Jet K X Y}
    {I : X → Prop} {J : Y → Prop} (hp : Maps p I J) (hq : Maps q I J) :
    Maps (Jet.branch B p q) I J := by
  intro x hx v
  rw [Flow.branch]
  split
  · exact hp x hx _
  · exact hq x hx _

def Next (I : X → Prop) (S : D → Prop) : (X × D) ⊕ Y → Prop
  | .inr _ => True
  | .inl (x,d) => I x ∧ S d

variable (I : X → Prop) (S : D → Prop) (p : Jet K X ((X × D) ⊕ Y))
  {f : X → Y} {g : D × Y → Y} (A : Build K g a) (B : Build K f b)
  (r : Jet K (D × Y) Y)

/-- The dense loop. At every recursive step the exact tape determines
the next state and the saved frame, as well as the argument of the
return operation. The equations identify the actual output. -/
def Many : (k : ℕ) → X → (Jet.many p A B k).Space → Prop
  | 0,x,v => I x ∧ out (Jet.many p A B 0) x v = f x
  | k+1,x,v => I x ∧
      match out p x v.1 with
      | .inr y => out (Jet.many p A B (k+1)) x v = y
      | .inl (z,d) => S d ∧ Many k z v.2 ∧
          out (Jet.many p A B (k+1)) x v = g (d,out (Jet.many p A B k) z v.2)

theorem many (hp : Maps p I (Next I S)) (k : ℕ) (x : X) (hx : I x)
    (v : (Jet.many p A B k).Space) : Many I S p A B k x v := by
  induction k generalizing x with
  | zero => exact ⟨hx,plain B x v⟩
  | succ k ih =>
    rw [Many]
    refine ⟨hx,?_⟩
    have hh := hp x hx v.1
    cases he : out p x v.1 with
    | inr y =>
      change out (p.link (Jet.after (Jet.many p A B k) A)) x v = _
      erw [link,he]
      rfl
    | inl t =>
      obtain ⟨z,d⟩ := t
      rw [he] at hh
      exact ⟨hh.2,ih z hh.1 v.2,by
        change out (p.link (Jet.after (Jet.many p A B k) A)) x v = _
        erw [link,he]
        exact (congrArg Prod.fst (Jet.after_recur (x:=z) (Jet.many p A B k) A d v.2)).trans
          (A.spec _).1⟩

/-- The factored loop additionally uses a fresh sub-tape when restoring
each saved frame. -/
def Nest : (k : ℕ) → X → (Jet.nest p r B k).Space → Prop
  | 0,x,v => I x ∧ out (Jet.nest p r B 0) x v = f x
  | k+1,x,v => I x ∧
      match out p x v.1 with
      | .inr y => out (Jet.nest p r B (k+1)) x v = y
      | .inl (z,d) => S d ∧ Nest k z v.2.1 ∧
          out (Jet.nest p r B (k+1)) x v = out r (d,out (Jet.nest p r B k) z v.2.1) v.2.2

theorem nest (hp : Maps p I (Next I S)) (k : ℕ) (x : X) (hx : I x)
    (v : (Jet.nest p r B k).Space) : Nest I S p B r k x v := by
  induction k generalizing x with
  | zero => exact ⟨hx,plain B x v⟩
  | succ k ih =>
    rw [Nest]
    refine ⟨hx,?_⟩
    have hh := hp x hx v.1
    cases he : out p x v.1 with
    | inr y =>
      change out (p.link (Jet.back (Jet.nest p r B k) r)) x v = _
      erw [link,he]
      rfl
    | inl t =>
      obtain ⟨z,d⟩ := t
      rw [he] at hh
      exact ⟨hh.2,ih z hh.1 v.2.1,by
        change out (p.link (Jet.back (Jet.nest p r B k) r)) x v = _
        erw [link,he]
        have hz := congrArg Prod.fst (Jet.back_run (x:=z) (Jet.nest p r B k) r d v.2.1 v.2.2)
        exact hz⟩

end WLMI.Height.Flow
end
