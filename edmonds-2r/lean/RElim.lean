import RElimTables

/-!
# A first-order controller for rectangular elimination

Each pivot enlarges the selected minor by one. A single bounded loop
uses the number of columns plus one as its fuel. Finding no pivot
returns the current result, including when a dimension is zero.
-/
set_option autoImplicit false
namespace SymbolicRank.Indexed
open Uniform Uniform.Pivoting

variable {E : Type} {γ : Env E} {J K : E → Type}
    [∀ w, Ix (J w)] [∀ w, Ix (K w)] {a : ∀ w, State (J w) (K w)}

def Makes.pivotStep {i : ∀ w, J w} {j : ∀ w, K w}
    (hj : Width γ J) (hk : Width γ K) (h : Reads γ (fun w => elimState (a w)))
    (hi : Index γ i) (hj' : Index γ j) :
    Makes γ (fun w => step (a w) (i w) (j w)) (fun _ => elimState) := by
  have rank : Num γ (fun w => (a w).result.r) := h.left.left
  have inv := h.left.right.right.right.mat hj
  have left := h.right.left.mat hj
  have right := h.right.right.left.mat hk
  have res := h.right.right.right.mat hk
  have p := res.get hi hj'
  have x := right.col hj'
  have y := left.row hi
  have c := res.col hj'
  have r := res.row hi
  unfold step
  refine (pivotUpdate true hk hj inv p x y).bind ?_
  intro D δ σ s g hg
  refine (pivotUpdate false (hj.sub s) (hj.sub s) (left.sub s)
    (p.sub s) (c.sub s) (y.sub s)).bind ?_
  intro T ε τ t l hl
  have st := s.trans t
  refine (pivotUpdate false (hk.sub st) (hk.sub st) (right.sub st)
    (p.sub st) (x.sub st) (r.sub st)).bind ?_
  intro U η υ u v hv
  have su := st.trans u
  refine (pivotUpdate false (hj.sub su) (hk.sub su) (res.sub su)
    (p.sub su) (c.sub su) (r.sub su)).bind ?_
  intro Z ζ ρ z b hb
  have sz := su.trans z
  refine (pivotPrepend (rank.sub sz) (hi.sub sz) (h.left.right.left.sub sz)).bind ?_
  intro P π α d f hf
  have sd := sz.trans d
  refine (pivotPrepend (rank.sub sd) (hj'.sub sd) (h.left.right.right.left.sub sd)).bind ?_
  intro Q χ β e k hₖ
  have ze := z.trans (d.trans e)
  have ue := u.trans ze
  have te := t.trans ue
  have result := (rank.succ.sub (s.trans te)).join
    ((hf.sub e).join (hₖ.join (hg.sub te)))
  exact Makes.pure (result.join
    ((hl.sub ue).join ((hv.sub ze).join (hb.sub (d.trans e)))))

def Makes.pivotLoop {n : E → ℕ} (hj : Width γ J) (hk : Width γ K)
    (hn : Num γ n) (h : Reads γ (fun w => elimState (a w))) :
    Makes γ (fun w => Pivoting.loop (n w) (a w)) (fun _ => elimResult) := by
  refine Makes.loop (Y := fun w _ => State (J w) (K w))
    (fun _ k x => Pivoting.loop k x) (fun _ _ => elimState) hn a h ?_ ?_
  · intro D δ σ s x hx
    simp only [Pivoting.loop]
    exact Makes.pure hx.left
  · intro D δ σ s k hk' x hx
    simp only [Pivoting.loop]
    refine Begin.start ?_
    have res := hx.right.right.right.mat (hk.sub s)
    refine Part.bind (pivotProbe (hj.sub s) (hk.sub s) res) ?_
    intro T ε τ t ans ha
    refine Part.option ha ?_ ?_
    · intro U η υ u he
      simp only [he]
      exact Part.done (hx.left.sub (t.trans u))
    · intro U η υ u ij he hij
      simp only [he]
      have su := s.trans (t.trans u)
      refine Part.bind (pivotStep (hj.sub su) (hk.sub su)
        (hx.sub (t.trans u)) hij.left hij.right) ?_
      intro Z ζ ρ l b hb
      exact Part.more b hb

variable [∀ w, DecidableEq (J w)] [∀ w, DecidableEq (K w)]

/-- One fixed syntax tree computes the rank, the pivot indices and a
padded inverse for every pair of addressable row and column domains. -/
def Makes.elim {A : ∀ w, Matrix (J w) (K w) Slot}
    (hj : Width γ J) (hk : Width γ K) (a : Reads γ (fun w => mat (A w))) :
    Makes γ (fun w => Job.elim (A w)) (fun _ => elimResult) := by
  unfold Job.elim
  refine (pivotStart hj hk a).bind ?_
  intro D δ σ s z hz
  exact pivotLoop (hj.sub s) (hk.sub s) ((Num.succ hk).sub s) hz

/-- The square case adds a single rank comparison. -/
def Makes.squareInv {A : ∀ w, Matrix (J w) (J w) Slot}
    (hj : Width γ J) (a : Reads γ (fun w => mat (A w))) :
    Makes γ (fun w => Job.squareInv (A w)) (fun _ => opt mat) := by
  unfold Job.squareInv
  refine (Makes.elim hj hj a).bind ?_
  intro D δ σ s z hz
  refine (Makes.visit δ).bind ?_
  intro T ε τ t _ _
  have test := Num.eq (a := fun w => (z (τ w)).r) (hz.left.sub t) (hj.sub (s.trans t))
  have inv := hz.right.right.right.sub t
  refine Makes.pure ?_
  simpa only [decide_eq_true_eq] using
    test.ite (R := fun _ => opt mat) (Reads.some inv) Reads.none

end SymbolicRank.Indexed
