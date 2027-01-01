import WLMI.Circuits.Slots

/-! # Searching one numerical input of a fixed generator -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical

variable {K : Type} [Field K] [DecidableEq K] {N : ℕ} {X Y Z : Ty}
namespace Expr
variable (h : 0 < N) (s : Fin N → K) (w : Name → ℕ)

def vary (a : Name) : {X Y : Ty} → Expr X Y → Expr (.nat ⊗ₜ X) Y
  | _,_,.slot b => if b = a then .atom .fst else .slot b
  | _,_,.atom op => .seq (.atom .snd) (.atom op)
  | _,_,.localGate f => .localGate f
  | _,_,.alphabet => .alphabet
  | _,_,.size => .size
  | _,_,.seq f g => .seq (.pair (.atom .fst) (vary a f)) (vary a g)
  | _,_,.pair f g => .pair (vary a f) (vary a g)
  | _,_,.ite b f g => .ite (vary a b) (vary a f) (vary a g)
  | _,_,.read f i => .read (vary a f) (vary a i)
  | _,_,.table f => .table (.seq
      (.pair (.seq (.atom .fst) (.atom .fst))
        (.pair (.seq (.atom .fst) (.atom .snd)) (.atom .snd))) (vary a f))
  | _,_,.loop z f => .loop (vary a z) (.seq
      (.pair (.seq (.atom .fst) (.atom .fst))
        (.pair (.seq (.atom .fst) (.atom .snd)) (.atom .snd))) (vary a f))

theorem vary_eval (p : Expr X Y) (a : Name) (i : ℕ) (x : X.val K N) :
    (p.vary a).eval h s w (i,x) = p.eval h s (Function.update w a i) x := by
  induction p with
  | atom | localGate | size | alphabet => rfl
  | slot b =>
    by_cases e : b = a <;> simp [vary,e,eval,Op.eval]
  | seq f g hf hg =>
    change (g.vary a).eval h s w (i,(f.vary a).eval h s w (i,x)) = _
    rw [hf,hg]; rfl
  | pair f g hf hg => simp only [vary,eval,hf,hg]
  | ite b f g hb hf hg => simp only [vary,eval,hb,hf,hg]
  | read f i hf hi => simp only [vary,eval,hf,hi]
  | table f hf => simp only [vary,eval,Op.eval,hf]
  | loop z f hz hf => simp only [vary,eval,Op.eval,hz,hf]

def seekStep (a : Name) (p : Expr X Y) (test : Expr (X ⊗ₜ Y) .bit) :
    Expr (X ⊗ₜ .nat ⊗ₜ Y) Y :=
  let x : Expr (X ⊗ₜ .nat ⊗ₜ Y) X := .atom .fst
  let prev : Expr (X ⊗ₜ .nat ⊗ₜ Y) Y := .seq (.atom .snd) (.atom .snd)
  let i : Expr (X ⊗ₜ .nat ⊗ₜ Y) .nat := .seq (.atom .snd) (.atom .fst)
  .ite (.seq (.pair x prev) test) prev (.seq (.pair i x) (p.vary a))

def seek (a : Name) (p : Expr X Y) (test : Expr (X ⊗ₜ Y) .bit) : Expr X Y :=
  .loop p (seekStep a p test)

theorem search_step {B : Type} (g : ℕ → B) (test : B → Bool) (start : B)
    {i n : ℕ} (hi : i < n) (hb : test (g i) = true) :
    test (iterate (fun j b => if test b then b else g j) start n) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [iterate]
    split
    · assumption
    · rename_i e
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
      · exact (e (ih h)).elim
      · exact hb

theorem seek_ok (a : Name) (p : Expr X Y) (test : Expr (X ⊗ₜ Y) .bit)
    (x : X.val K N) (i : ℕ) (hi : i < N)
    (he : test.eval h s w (x,p.eval h s (update w a i) x) = true) :
    test.eval h s w (x,(p.seek a test).eval h s w x) = true := by
  have e (j : ℕ) (u : Y.val K N) :
      (seekStep a p test).eval h s w (x,j,u) =
        if test.eval h s w (x,u) then u else p.eval h s (update w a j) x := by
    simp only [seekStep,eval,Op.eval]
    rw [vary_eval h s w p a j x]
    split <;> simp_all
  simp only [seek,eval,e]
  exact search_step (fun j => p.eval h s (update w a j) x)
    (fun y => test.eval h s w (x,y)) (p.eval h s w x) hi he

end Expr
end WLMI.Design
end

/-! # A polynomial-size trial search with no height-dependent advice -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical

structure Site where
  w : Twin.World
  N : ℕ
  pos : 0 < N

abbrev Site.K (p : Site) := p.w.El
abbrev Ty.here (X : Ty) (p : Site) := X.val p.K p.N
variable {X Y Z : Ty}

def Certifies (test : Expr (X ⊗ₜ Y) .bit)
    (R : ∀ p, X.here p → Y.here p → Prop) : Prop :=
  ∀ p : Site, ∀ (s : Fin p.N → p.K) w x y,
    test.eval p.pos s w (x,y) = true ↔ R p x y

namespace Expr
variable {test : Expr (X ⊗ₜ Y) .bit} {R : ∀ p, X.here p → Y.here p → Prop}

theorem sweep (e : Expr X Y) (h : Certifies test R) (A : Finset Name) :
    ∃ f : Expr X Y, ∀ p : Site, ∀ (s : Fin p.N → p.K) (w v : Name → ℕ) x,
      (∀ a ∈ A, v a < p.N) →
      (∀ a ∈ e.names, a ∉ A → v a = w a) →
      R p x (e.eval p.pos s v x) → R p x (f.eval p.pos s w x) := by
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨e,fun p s w v x _ hv hv' => ?_⟩
    rwa [←same_eval e p.pos s (a:=v) (b:=w) (fun a ha => hv a ha (by simp))]
  | @insert i A _ ih =>
    obtain ⟨f,hf⟩ := ih
    refine ⟨f.seek i test,?_⟩
    intro p s w v x hl hv he
    apply (h p s w x _).mp
    apply seek_ok p.pos s w i f test x (v i) (hl i (by simp))
    apply (h p s w x _).mpr
    refine hf p s _ v x (fun a ha => hl a (mem_insert_of_mem ha)) ?_ he
    intro a ha u
    by_cases g : a = i
    · subst a; simp
    · rw [update_of_ne g]
      exact hv _ ha (by simp [g,u])

theorem lock (e : Expr X Y) (h : Certifies test R) :
    ∃ f : Expr X Y, ∀ p : Site, ∀ (s : Fin p.N → p.K) (w : Name → ℕ) (x : X.here p) (t : ℕ),
      R p x (e.atHeight p.pos s t x) → R p x (f.eval p.pos s w x) := by
  obtain ⟨f,hf⟩ := sweep e h e.names
  refine ⟨f,fun p s w x t he => hf p s w (assign p.N t) x ?_ ?_ he⟩
  · intro a _
    exact (min_le_right ..).trans_lt (Nat.sub_lt p.pos (by decide))
  · exact fun a ha e => (e ha).elim

end Expr
end WLMI.Design
end
