import RElimState
import RLoop

/-!
# Pivot search and entrywise tables

A pivot scan converts the linear position into a row and a column.
Only the cell at that position is tested. All four update tables use
the same fixed entry formula with different views of the old state.
-/
set_option autoImplicit false
namespace SymbolicRank.Indexed
open Uniform Uniform.Pivoting

variable {E : Type} {γ : Env E} {J K : E → Type}
    [∀ w, Ix (J w)] [∀ w, Ix (K w)] {A : ∀ w, Matrix (J w) (K w) Slot}

def Makes.pivotPrepend {r : E → ℕ} {i : ∀ w, J w} {f : ∀ w, Fin (r w) → J w}
    (hr : Num γ r) (hi : Index γ i) (hf : Reads γ (fun w => vec idx (f w))) :
    Makes γ (fun w => prepend (i w) (f w)) (fun _ => vec idx) := by
  unfold prepend
  refine Makes.tab (I := fun w => Fin (r w + 1)) hr.succ ?_
  intro D δ σ s k hk
  exact Makes.pure (Reads.pivotPrepend (hi.sub s) (hf.sub s) hk)

def Makes.pivotUpdate (pos : Bool) {p : E → Slot}
    {x : ∀ w, J w → Slot} {y : ∀ w, K w → Slot}
    (hj : Width γ J) (hk : Width γ K) (ha : M γ A) (hp : Wire γ p)
    (hx : V γ x) (hy : V γ y) :
    Makes γ (fun w => update pos (A w) (p w) (x w) (y w)) (fun _ => mat) := by
  unfold update
  refine Makes.matrix hj hk ?_
  intro D δ σ s i j hi hj'
  exact pivotCell pos (ha s i j hi hj') (hp.sub s) (hx s i hi) (hy s j hj')

def Makes.pivotProbe (hj : Width γ J) (hk : Width γ K) (ha : M γ A) :
    Makes γ (fun w => probe (A w)) (fun _ => opt (pair idx idx)) := by
  unfold probe
  refine Makes.scan (hj.prod hk) ?_
  intro D δ σ s e he
  have hi := he.fst (hk.sub s)
  have hj' := he.snd (hk.sub s)
  refine (Makes.nz (ha s _ _ hi hj')).bind ?_
  intro T ε τ t b hb
  refine Makes.pure (Bit.ite (p := b) (R := fun _ => opt (pair idx idx)) hb ?_ Reads.none)
  exact Reads.some (R := fun _ => pair idx idx) ((hi.sub t).join (hj'.sub t))

def Makes.pivotZeros (hj : Width γ J) (hk : Width γ K) :
    Makes γ (fun w => zeros (J w) (K w)) (fun _ => mat) := by
  unfold zeros
  refine Makes.matrix hj hk ?_
  intro D δ σ s i j hi hj'
  exact Makes.pure Wire.zero

def Makes.pivotEye [∀ w, DecidableEq (J w)] (hj : Width γ J) :
    Makes γ (fun w => eye (J w)) (fun _ => mat) := by
  unfold eye
  refine Makes.matrix hj hj ?_
  intro D δ σ s i j hi hj'
  refine Makes.pure ?_
  simpa only [decide_eq_true_eq] using Wire.choose (hi.eq hj') Wire.one Wire.zero

def Reads.emptyPivots (γ : Env E) (J : E → Type) [∀ w, Ix (J w)] :
    Reads γ (fun w => Indexed.vec idx (Fin.elim0 : Fin 0 → J w)) :=
  ⟨.empty,fun _ i => Fin.elim0 i⟩

def Makes.pivotStart [∀ w, DecidableEq (J w)] [∀ w, DecidableEq (K w)]
    (hj : Width γ J) (hk : Width γ K) (a : Reads γ (fun w => mat (A w))) :
    Makes γ (fun w => start (A w)) (fun _ => elimState) := by
  unfold start
  refine (pivotZeros hk hj).bind ?_
  intro D δ σ s g hg
  refine (pivotEye (hj.sub s)).bind ?_
  intro T ε τ t l hl
  refine (pivotEye (hk.sub (s.trans t))).bind ?_
  intro Z ζ ρ u r hr
  have v := s.trans (t.trans u)
  have f := Reads.emptyPivots ζ (fun w => J (σ (τ (ρ w))))
  have k := Reads.emptyPivots ζ (fun w => K (σ (τ (ρ w))))
  have result := (Num.lit 0).join (f.join (k.join (hg.sub (t.trans u))))
  exact Makes.pure (result.join ((hl.sub u).join (hr.join (a.sub v))))

end SymbolicRank.Indexed
