import FastLDMI.Tier.Switch

/-!
# Absorption of a self contact in a single new history row

The row computation is a restriction to the axes of this component.
An entry outside that range can be shared with another packet.
-/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier
open Polar Bundle Arbor
noncomputable section
variable {V U W I K : Type} [Field K] [Fintype V] [DecidableEq V]
  [Fintype U] [DecidableEq U] [Fintype I] [DecidableEq I]
  {C D : V → Prop} {e : U → V}
  {g : V → I} {L B : Matrix V V K} {A M : Polar.Change V K}

variable {P : Book V K} {x : Bed V K} {h i j : V}
  {k : U} {q r : V → ℤ} {f : V → K} {l : ℤ}
  {J : Finset U}

variable {p : V → ℤ} {v : V → K} {δ : ℤ} {N : Polar.Change V K} {t : Twig V K}

variable {P₀ : Book V K} {d : Disk V K} {Y : Bin V K} {j₀ : U}

variable {u : Store V K} {c : V → Twig V K}


open Polar.Frontier
variable {D₀ : Disk V K} {a b : U} {Z : Bin V K} {P₁ : Book V K}


def rowSum (C : V → Prop) (h : V) (B L : Matrix V V K) : V → K := by
  classical
  exact fun j => ∑ i, if C i then B h i * L i j else 0

def Disk.absorb (d : Disk V K) (C : V → Prop) (h : V) (B : Matrix V V K) : Disk V K :=
  {d with linear := d.linear + vecMulVec (Star.unitVec K h) (rowSum C h B d.linear)
          skew := adjust h (B h) (clean h B + d.skew)
          history := insert h d.history}

def LegalContact (C : V → Prop) (q : V → ℤ) (B : Matrix V V K) :=
  ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V}, Span C e →
    Alt (B.submatrix e e) ∧ Respects (-(q ∘ e)) (q ∘ e) (B.submatrix e e)

def ActContact (C : V → Prop) (M O : Polar.Change V K) (B : Matrix V V K) :=
  ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V}, Span C e →
    block e O = slide (B.submatrix e e) * block e M

omit [DecidableEq V] [DecidableEq U] in
theorem rowSum_sub (s : Span C e) (h j : V) (B L : Matrix V V K) :
    rowSum C h B L j = ∑ i, B h (e i) * L (e i) j := by
  classical
  unfold rowSum
  rw [← s.sum]
  · exact sum_congr rfl fun i _ => if_pos (s.mem _)
  intro i t
  exact if_neg t

omit [Fintype V] [Fintype U] in
theorem clean_sub (s : Span C e) (n : e k = h) (B : Matrix V V K) :
    (clean h B).submatrix e e = clean k (B.submatrix e e) := by
  ext i j
  rw [clean,submatrix_apply,Matrix.sub_apply]
  have t := congrFun (congrFun (spoke_sub (f := -(B h)) s n) i) j
  rw [submatrix_apply] at t
  rw [t,← n]
  rfl

omit [Fintype V] [Fintype U] [DecidableEq U] [DecidableEq V] in
theorem adjust_sub (n : e k = h) (f : V → K) (B : Matrix V V K) :
    (adjust h f B).submatrix e e = adjust k (f ∘ e) (B.submatrix e e) := by rw [← n]; rfl

theorem Disk.absorb_pack (s : Span C e) (n : e k = h) :
    (d.absorb C h B).pack e a k = (d.pack e a k).absorb (B.submatrix e e) := by
  have l : (d.absorb C h B).linear.submatrix e e =
      fork k ((B.submatrix e e) k) * d.linear.submatrix e e := by
    ext i j
    rw [fork_row,submatrix_apply,absorb]
    simp only [add_apply,vecMulVec_apply,Star.delta,rowSum_sub s,submatrix_apply,← n,
      s.inj.eq_iff,ite_mul,one_mul,zero_mul]
  have r : (d.absorb C h B).skew.submatrix e e =
      adjust k ((B.submatrix e e) k) (clean k (B.submatrix e e) + d.skew.submatrix e e) := by
    rw [absorb,adjust_sub n,← clean_sub s n,← n]
    rfl
  simp only [pack,Packet.absorb,l,r]

variable {O : Polar.Change V K}


namespace File
variable (w : File P P₀ Y C h q M l d A N)
include w

theorem absorb (v : LegalContact C q B) (m : ActContact C M O B) :
    File P P₀ Y C h q O l (d.absorb C h B) A N := by
  refine ⟨w.old,w.children,⟨w.linked.start,w.linked.mate,w.linked.payment,
    w.linked.hidden,?_,?_,?_⟩,w.center,w.positive,w.price⟩
  · intro i p t j r
    have y : i ≠ h := by intro e; exact t (mem_insert.mpr (Or.inl e))
    have z : i ∉ d.history := fun n => t (mem_insert_of_mem n)
    simp [Disk.absorb,vecMulVec_apply,y,w.linked.sparse _ p z _ r]
  · intro U _ _ e s j k t n
    rw [Disk.absorb_pack s n]
    apply (w.linked.valid s j k t n).absorb (v s).1 _ w.positive
    have y := w.price.view s n
    rw [w.linked.base s t n] at y
    have g := (v s).2
    rw [y] at g
    exact g
  intro U _ _ e s j k t n
  apply (installed_iff s n j w.linked.mate w.linked.payment).mpr
  rw [Disk.absorb_pack s n]
  refine ⟨w.linked.sum s t n,w.linked.base s t n,?_⟩
  rw [m s,Installed.effect w.linked s t n,
    (w.linked.valid s j k t n).absorb_change (v s).1,Matrix.mul_assoc]

end File

end
end FastLDMI.Tier
