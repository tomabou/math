import RFacViews
import RMatrix

/-!
# First-order evaluation and assembly of entry networks

A pencil entry requires one inner product and an addition. The transfer
family shares five matrix products, one negation table and two difference
tables across all the choices of row and column.
-/
set_option autoImplicit false
namespace SymbolicRank.Indexed.Makes
open Uniform

variable {E : Type} {γ : Env E} {I J K : E → Type}
    [∀ w, Ix (I w)] [∀ w, Ix (J w)] [∀ w, Ix (K w)]
    {A : ∀ w, Matrix (J w) (K w) Slot} {B : ∀ w, I w → Matrix (J w) (K w) Slot}
    {x : ∀ w, I w → Slot} {g : ∀ w, Matrix (K w) (J w) Slot}
    {z : ∀ w, UpdateSlots (I w) (J w) (K w)}

def eval (hi : Width γ I) (hj : Width γ J) (hk : Width γ K)
    (ha : M γ A) (hb : Sheets γ B) (hx : V γ x) :
    Makes γ (fun w => Job.eval (A w) (B w) (x w)) (fun _ => mat) := by
  unfold Job.eval
  refine matrix hj hk ?_
  intro D δ σ s j k aj ak
  have column : V δ (fun w i => B (σ w) i (j w) (k w)) :=
    fun {_ _ _} t i ai => hb (s.trans t) i _ _ ai (aj.sub t) (ak.sub t)
  refine (dot (hi.sub s) (hx.sub s) column).bind ?_
  intro T ε τ t d hd
  exact add ((ha s j k aj ak).sub t) hd

private def negTable (hj : Width γ J) (hk : Width γ K) (ha : M γ A) :
    Makes γ (fun w => Job.matrix fun i j => Job.neg (A w i j)) (fun _ => mat) :=
  matrix hj hk (fun s i j a b => neg (ha s i j a b))

private def diffTable {C : ∀ w, Matrix (J w) (K w) Slot}
    (hj : Width γ J) (hk : Width γ K) (ha : M γ A) (hc : M γ C) :
    Makes γ (fun w => Job.matrix fun i j => Job.sub (A w i j) (C w i j)) (fun _ => mat) :=
  matrix hj hk (fun s i j a b => subGate (ha s i j a b) (hc s i j a b))

def entries (hi : Width γ I) (hj : Width γ J) (hk : Width γ K)
    (hz : Reads γ (fun w => factors (z w))) (ha : M γ A) (hg : M γ g) :
    Makes γ (fun w => Job.entries (z w) (A w) (g w)) (fun _ => family) := by
  have ht := hi.prod Width.bool
  have left := hz.factorLeft
  have right := hz.factorRight hk
  unfold Job.entries
  refine (mm hk hj ht hg left).bind ?_
  intro D₁ δ₁ σ₁ s₁ gu hgu
  have gu' := hgu.mat (ht.sub s₁)
  refine (mm (ht.sub s₁) (hk.sub s₁) (ht.sub s₁) (right.sub s₁) gu').bind ?_
  intro D₂ δ₂ σ₂ s₂ lgu hlgu
  have p₂ := s₁.trans s₂
  refine (mm (hj.sub p₂) (hk.sub p₂) (ht.sub p₂) (ha.sub p₂) (gu'.sub s₂)).bind ?_
  intro D₃ δ₃ σ₃ s₃ agu hagu
  have p₃ := p₂.trans s₃
  refine ((mm hk hj hk hg ha).sub p₃).bind ?_
  intro D₄ δ₄ σ₄ s₄ ga hga
  have p₄ := p₃.trans s₄
  refine (mm (ht.sub p₄) (hk.sub p₄) (hk.sub p₄) (right.sub p₄)
    (hga.mat (hk.sub p₄))).bind ?_
  intro D₅ δ₅ σ₅ s₅ lga hlga
  have t₅ := s₄.trans s₅
  have p₅ := p₃.trans t₅
  refine (negTable (ht.sub p₅) (ht.sub p₅)
    ((hlgu.sub (s₃.trans t₅)).mat (ht.sub p₅))).bind ?_
  intro D₆ δ₆ σ₆ s₆ c hc
  have p₆ := p₅.trans s₆
  refine (diffTable (hj.sub p₆) (ht.sub p₆) (left.sub p₆)
    ((hagu.sub (t₅.trans s₆)).mat (ht.sub p₆))).bind ?_
  intro D₇ δ₇ σ₇ s₇ o ho
  have p₇ := p₆.trans s₇
  refine (diffTable (ht.sub p₇) (hk.sub p₇) (right.sub p₇)
    ((hlga.sub (s₆.trans s₇)).mat (hk.sub p₇))).bind ?_
  intro D₈ δ₈ σ₈ s₈ v hv
  have tables := (hc.sub (s₇.trans s₈)).join ((ho.sub s₈).join hv)
  refine Makes.pure (tables.weaken ?_)
  intro w d h
  exact ⟨fun _ _ => h.1, fun j _ a => h.2.1 j a, fun _ k a => h.2.2 a k⟩

end SymbolicRank.Indexed.Makes
