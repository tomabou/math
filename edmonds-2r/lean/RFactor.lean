import RFacEntry
import RElim
import UFactor

/-!
# First-order construction of the rank-two factors

A comparison with the rank decides whether the current channel has
a pivot. A successful comparison permits a lookup in the selected
column list. Otherwise the zero wire pads the missing channel.
-/
set_option autoImplicit false
namespace SymbolicRank.Indexed.Makes
open Uniform

variable {E : Type} {γ : Env E} {I J K : E → Type}
    [∀ w, Ix (I w)] [∀ w, Ix (J w)] [∀ w, Ix (K w)]
    {A : ∀ w, Matrix (J w) (K w) Slot} {B : ∀ w, I w → Matrix (J w) (K w) Slot}

private def channelSelect {v : ∀ w, K w → Slot} {r : E → ℕ}
    {g : ∀ w, Fin (r w) → K w} {b : E → Bool}
    (hr : Num γ r) (hg : Reads γ (fun w => vec idx (g w))) (hv : V γ v) (hb : Index γ b) :
    Makes γ (fun w => Pure.pure (Coeff.select (g w) (v w) (b w))) (fun _ => wire) := by
  have pos : Num γ (fun w => Coeff.index (b w)) := by
    refine Simple.congr hb ?_
    intro w
    change Word.num (Ix.equiv (b w)).val = Word.num (Coeff.index (b w))
    cases b w <;> rfl
  refine Makes.ifCases _ (pos.lt hr) ?_ ?_
  · intro D δ σ s e
    have lt : ∀ w, Coeff.index (b (σ w)) < r (σ w) := fun w => of_decide_eq_true (e w)
    let a := fun w => (⟨_,lt w⟩ : Fin (r (σ w)))
    have h : Index δ (fun w => g (σ w) (a w)) := hg.vec s a (pos.sub s)
    simp only [Coeff.select,dif_pos (lt _)]
    exact Makes.pure (hv s _ h)
  · intro D δ σ s e
    have ge : ∀ w, ¬ Coeff.index (b (σ w)) < r (σ w) := fun w => of_decide_eq_false (e w)
    simp only [Coeff.select,dif_neg (ge _)]
    exact Makes.pure Wire.zero

variable [∀ w, DecidableEq (J w)] [∀ w, DecidableEq (K w)]

def singleFactor (hj : Width γ J) (hk : Width γ K) (ha : M γ A) :
    Makes γ (fun w => Job.singleFactor (A w)) (fun _ => factorPair) := by
  unfold Job.singleFactor
  refine (matrix hj hk ?_).bind ?_
  · intro D δ σ s i j a b
    exact Makes.pure (ha s i j a b)
  intro D δ σ s a h
  refine (Makes.elim (hj.sub s) (hk.sub s) h).bind ?_
  intro T ε τ t e he
  have st := s.trans t
  have m := (h.sub t).mat (hk.sub st)
  have rank : Num ε (fun w => (e w).r) := he.left
  have pivots := he.right.right.left
  refine (mm (hk.sub st) (hj.sub st) (hk.sub st) (he.right.right.right.mat (hj.sub st)) m).bind ?_
  intro U η υ u product hp
  have su := st.trans u
  refine (matrix (hj.sub su) Width.bool ?_).bind ?_
  · intro Z ζ ρ z j b aj ab
    have tz := u.trans z
    exact channelSelect (rank.sub tz) (pivots.sub tz) ((m.sub tz).row aj) ab
  intro Z ζ ρ z l hl
  refine (matrix Width.bool (hk.sub (su.trans z)) ?_).bind ?_
  · intro P π α q b k ab ak
    have tq := u.trans (z.trans q)
    have p := (hp.mat (hk.sub su)).sub (z.trans q)
    exact channelSelect (rank.sub tq) (pivots.sub tq) (p.col ak) ab
  intro Q χ β t' r hr
  exact Makes.pure ((hl.sub t').join hr)

def factor (hi : Width γ I) (hj : Width γ J) (hk : Width γ K) (hb : Sheets γ B) :
    Makes γ (fun w => Job.factor (B w)) (fun _ => factors) := by
  unfold Job.factor
  refine (tab (R := fun _ => factorPair) hi ?_).bind ?_
  · intro D δ σ s i a
    exact singleFactor (hj.sub s) (hk.sub s) ((hb.sub s).sheet a)
  intro D δ σ s p hp
  exact Makes.pure hp

end SymbolicRank.Indexed.Makes
