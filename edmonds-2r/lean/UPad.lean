import UNet
import ULoop

/-!
# A constant-time view of a smaller active support

For each omitted block use a zero row and column of the transition
matrix, input (1,0) and output [0,1]. The added scalar term vanishes.
Padding keeps the original array addresses and dimensions. No search
for an index in a changing list is needed.
-/
set_option autoImplicit false
namespace SymbolicRank.Uniform
variable {I F : Type} [Field F]

abbrev Mask (I : Type) := I → Bool
def inside (S : Mask I) := fun i => S i = true
def clip (S : Mask I) (x : I → F) (i : I) : F := if S i then x i else 0

theorem clip_on (S : Mask I) (x : I → F) : On (inside S) (clip S x) :=
  fun _ h => if_neg h

theorem clip_eq {S : Mask I} {x : I → F} (h : On (inside S) x) : clip S x = x := by
  funext i
  by_cases hi : S i = true
  · exact if_pos hi
  · exact (if_neg hi).trans (h i hi).symm

namespace Padding
noncomputable section
def keep (S : Mask I) : Module.End F (Space I F) :=
  LinearMap.pi (fun i => if S i then pr i else 0)

theorem keep_apply (S : Mask I) (v : Space I F) (i : I) :
    keep S v i = if S i then v i else 0 := by
  change (if S i then pr i else (0 : Space I F →ₗ[F] V F)) v = _
  split <;> rfl

theorem X_keep (S : Mask I) (x : I → F) (v : Space I F) :
    X x (keep S v) = X (clip S x) v := by
  funext i
  by_cases h : S i <;> simp [keep_apply,clip,h]

theorem fixed (S : Mask I) (x : I → F) (v : Space I F) :
    keep S (X (clip S x) v) = X (clip S x) v := by
  funext i
  by_cases h : S i <;> simp [keep_apply,clip,h]

variable [DecidableEq I] [Fintype I]

def row (p : Net I F) (S : Mask I) (i : I) :=
  if S i then p.row i else LinearMap.snd F F F

def pad (p : Net I F) (S : Mask I) : Net I F where
  C := keep S ∘ₗ p.C ∘ₗ keep S
  a := ∑ i, row p S i ∘ₗ pr i
  b i := if S i then p.b i else e F

variable (p : Net I F) (S : Mask I) (x : I → F)

theorem pad_row (i : I) : (pad p S).row i = row p S i := by
  apply LinearMap.ext
  intro v
  change (∑ j, row p S j ∘ₗ pr j) (ins i v) = _
  rw [LinearMap.sum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [h]
  · simp

theorem active (h : p.Target true (inside S)) : (pad p S).Active := by
  constructor
  · intro i
    by_cases hi : S i
    · simpa only [pad,if_pos hi] using (show p.b i ≠ 0 from h.1 i hi)
    · simp [pad,hi,e]
  · intro i
    rw [pad_row,row]
    split
    · rename_i hi; exact h.2 rfl i hi
    · exact fun z => one_ne_zero (LinearMap.congr_fun z (f F))

theorem regular : (pad p S).OK x ↔ p.OK (clip S x) := by
  simp only [Net.OK,LinearMap.isUnit_iff_ker_eq_bot,LinearMap.ker_eq_bot',
    Net.D,LinearMap.sub_apply,Module.End.one_apply,Module.End.mul_apply,sub_eq_zero]
  have eq (v) : X x ((pad p S).C v) = X (clip S x) (p.C (keep S v)) := X_keep ..
  constructor
  · intro reg v hv
    have k : keep S v = v := (congrArg (keep S) hv).trans ((fixed ..).trans hv.symm)
    apply reg
    rw [eq,k]
    exact hv
  · intro reg v hv
    rw [eq] at hv
    have k : keep S v = v := (congrArg (keep S) hv).trans ((fixed ..).trans hv.symm)
    rw [k] at hv
    exact reg _ hv

theorem scalar : (pad p S).ScalarTest x ↔ p.ScalarTest (clip S x) := by

  rw [Net.ScalarTest,Net.ScalarTest,← regular]
  apply and_congr_right
  intro ok
  let v := (pad p S).R x (pad p S).b
  have hv (i : I) : v i = x i • ((if S i then p.b i else e F) +
      (if S i then p.C (keep S v) i else 0)) := by
    change v i = x i • ((pad p S).b i + _) 
    rw [← keep_apply]
    exact congrFun (Net.R_solve ok (pad p S).b) i
  have eq : p.R (clip S x) p.b = keep S v := by
    apply Net.R_unique ((regular p S x).mp ok)
    funext i
    rw [keep_apply,X_apply,clip,Pi.add_apply]
    by_cases hi : S i
    · simpa only [if_pos hi] using hv i
    · simp [hi]
  have vals : (pad p S).h x = p.h (clip S x) := by
    change (pad p S).a v = p.a (p.R (clip S x) p.b)
    rw [eq, Net.a_expand,Net.a_expand]
    apply Finset.sum_congr rfl
    intro i _
    rw [pad_row,row,keep_apply]
    by_cases hi : S i
    · simp [hi]
    · rw [if_neg hi,if_neg hi,hv i]
      simp [hi,e]
  rw [vals]

theorem absent (no : ¬ (pad p S).N (fun _ => True)) : ¬ p.N (inside S) := by
  rintro ⟨v,on,t⟩
  exact no ⟨v,fun _ n => (n trivial).elim,(scalar p S v).mpr (by rwa [clip_eq on])⟩

omit [Fintype I] in
theorem keep_coord (j : I × Bool) :
    keep S (coordV F j) = if S j.1 then coordV F j else 0 := by
  funext i
  rw [keep_apply]
  by_cases h : i = j.1
  · subst i; split <;> rfl
  · simp [coordV,h,ite_apply]
end
end Padding

def Network.pad (r : Network I) (S : Mask I) : Network I where
  coeff := Matrix.of fun i j => if S i.1 && S j.1 then r.coeff i j else 0
  out i := if S i.1 then r.out i else if i.2 then 1 else 0
  inp i := if S i.1 then r.inp i else if i.2 then 0 else 1

open Padding
variable [Fintype I] [DecidableEq I] [Height F]

theorem Tape.Net.pad {s : Tape F} {r : Network I} {p : SymbolicRank.Net I F} {b : ℕ}
    (hp : s.Net r p b) (S : Mask I) (pos : 1 ≤ b) : s.Net (r.pad S) (Padding.pad p S) b := by
  have z := s.zero.mono pos
  have one := s.one.mono pos
  constructor
  · intro i j
    change s.Val (if S i.1 && S j.1 then r.coeff i j else 0)
      (entryV (keep S (p.C (keep S (coordV F j)))) i) b
    rw [keep_coord]
    by_cases hi : S i.1 <;> by_cases hj : S j.1
    · simpa [hi,hj,entryV,keep_apply,netC] using hp.coeff i j
    all_goals simp [hi,hj,entryV,keep_apply,z]
  · rintro ⟨i,k⟩
    change s.Val (if S i then r.out (i,k) else if k then 1 else 0)
      ((Padding.pad p S).row i (if k then f F else e F)) b
    rw [pad_row,row]
    by_cases hi : S i
    · rw [if_pos hi,if_pos hi]
      exact hp.out (i,k)
    · rw [if_neg hi,if_neg hi]
      cases k
      · exact z
      · exact one
  · rintro ⟨i,k⟩
    by_cases hi : S i
    · simpa [Network.pad,entryV,Padding.pad,hi] using hp.inp (i,k)
    · cases k
      · simpa [Network.pad,entryV,Padding.pad,hi,e] using one
      · simpa [Network.pad,entryV,Padding.pad,hi,e] using z
end SymbolicRank.Uniform
