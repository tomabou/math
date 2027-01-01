import RTinyCut

/-!
# Sparse views for the scalar and edge probes

The grid value paired with a node can be read in any later environment.
A new head tests one index equality, with an expression selecting the
grid value or the previous lookup. Padding uses a separate selection
on the sum tag, so the empty ambient domain presents no difficulty.
-/
set_option autoImplicit false
namespace SymbolicRank.Indexed
open Uniform Uniform.ShortProbe

structure Probe {E : Type} (γ : Env E) {I : E → Type}
    [∀ w, Ix (I w)] [∀ w, DecidableEq (I w)] (l : ∀ w, List (Pair (I w))) : Type 1 where
  nodes : Nodes γ (fun w => ShortProbe.nodes (l w))
  lookup : ∀ {D : Type} {δ : Env D} {σ : D → E}, Pull γ δ σ →
    ∀ (z : D → Slot), Wire δ z → ∀ (G : D → Fin 42 → Slot), V δ G →
      ∀ (i : ∀ w, I (σ w)), Index δ i →
        Wire δ (fun w => ShortProbe.pick (z w) (G w) (i w) (l (σ w)))

namespace Probe
variable {E D : Type} {γ : Env E} {δ : Env D} {σ : D → E}
    {I : E → Type} [∀ w, Ix (I w)] [∀ w, DecidableEq (I w)]
    {l v : ∀ w, List (Pair (I w))}

def sub (h : Probe γ l) (s : Pull γ δ σ) : Probe δ (fun w => l (σ w)) :=
  ⟨h.nodes.sub s,fun t => h.lookup (s.trans t)⟩

def congr (h : Probe γ l) (e : ∀ w, l w = v w) : Probe γ v :=
  (funext e : l = v) ▸ h

def pick (h : Probe γ l) {z : E → Slot} {G : E → Fin 42 → Slot} {i : ∀ w, I w}
    (hz : Wire γ z) (hg : V γ G) (hi : Index γ i) :
    Wire γ (fun w => ShortProbe.pick (z w) (G w) (i w) (l w)) :=
  h.lookup (Pull.refl γ) z hz G hg i hi

def vector (h : Probe γ l) {G : E → Fin 42 → Slot} (hg : V γ G) :
    V γ (fun w => ShortProbe.vector 0 (G w) (l w)) := by
  intro D δ σ s i hi
  exact (h.sub s).pick Wire.zero (hg.sub s) hi

def branch {b : E → Bool} (hb : Bit γ b)
    (yes : ∀ {Z : Type} {ζ : Env Z} {ρ : Z → E}, Pull γ ζ ρ →
      (∀ j, b (ρ j) = true) → Probe ζ (fun j => l (ρ j)))
    (no : ∀ {Z : Type} {ζ : Env Z} {ρ : Z → E}, Pull γ ζ ρ →
      (∀ j, b (ρ j) = false) → Probe ζ (fun j => l (ρ j))) :
    Probe γ l := by
  refine ⟨Nodes.branch hb (fun s e => (yes s e).nodes) (fun s e => (no s e).nodes),?_⟩
  intro D δ σ s z hz G hg i hi
  exact Reads.shortCases (hb.sub s)
    (fun t e => (yes (s.trans t) e).pick (hz.sub t) (hg.sub t) (hi.sub t))
    (fun t e => (no (s.trans t) e).pick (hz.sub t) (hg.sub t) (hi.sub t))

def nil : Probe γ (fun w => ([] : List (Pair (I w)))) := by
  refine ⟨Nodes.nil,?_⟩
  intro D δ σ s z hz G hg i hi
  exact hz

def cons (h : Probe γ l) {a : ∀ w, Pair (I w)} (ha : Index γ a) :
    Probe γ (fun w => a w :: l w) := by
  have hw : Width γ (fun _ => Fin 42) := Num.lit 42
  have hi := ha.fst hw
  have ht := ha.snd hw
  refine ⟨h.nodes.cons hi,?_⟩
  intro D δ σ s z hz G hg i hi'
  have eq := Index.eq hi' (hi.sub s)
  have g := hg.get (ht.sub s)
  refine (Wire.choose eq g (h.lookup s z hz G hg i hi')).congr ?_
  intro w
  simp only [ShortProbe.pick,decide_eq_true_eq]

omit [∀ w, DecidableEq (I w)] in
private def padding {a : ∀ w, Piece (I w)} (ha : Index γ a) :
    Bit γ (fun w => (a w).isLeft) := by
  refine (Num.lt ha (Num.lit 1)).congr ?_
  intro w
  dsimp only
  cases a w with
  | inl i =>
    change Word.flag (decide (i.val < 1)) = Word.flag true
    rw [decide_eq_true i.isLt]
  | inr p =>
    change Word.flag (decide (1 + (Ix.equiv p).val < 1)) = Word.flag false
    rw [decide_eq_false (by omega : ¬1 + (Ix.equiv p).val < 1)]

omit [∀ w, DecidableEq (I w)] in
private def payload {a : ∀ w, Piece (I w)} (ha : Index γ a)
    (ne : ∀ w, (a w).isLeft = false) :
    Index γ (fun w => (a w).getRight (Sum.isLeft_eq_false.mp (ne w))) := by
  refine (Num.minus ha (Num.lit 1)).congr ?_
  intro w
  let p := (a w).getRight (Sum.isLeft_eq_false.mp (ne w))
  have back : a w = Sum.inr p := (Sum.inr_getRight _ _).symm
  change Word.num ((Ix.equiv (a w)).val - 1) = Word.num (Ix.equiv p).val
  rw [back]
  change Word.num (1 + (Ix.equiv p).val - 1) = _
  rw [Nat.add_sub_cancel_left]

def prepend (h : Probe γ l) {a : ∀ w, Piece (I w)} (ha : Index γ a) :
    Probe γ (fun w => ShortProbe.prepend (a w) (l w)) := by
  refine branch (padding ha) ?_ ?_
  · intro D δ σ s e
    refine (h.sub s).congr ?_
    intro w
    have y := e w
    cases eq : a (σ w) with
    | inl => rfl
    | inr =>
      rw [eq] at y
      exact (Bool.false_ne_true y).elim
  · intro D δ σ s e
    refine ((h.sub s).cons (payload (ha.sub s) e)).congr ?_
    intro w
    exact congrArg (fun t => ShortProbe.prepend t (l (σ w)))
      (Sum.inr_getRight (a (σ w)) (Sum.isLeft_eq_false.mp (e w)))

end Probe
end SymbolicRank.Indexed
