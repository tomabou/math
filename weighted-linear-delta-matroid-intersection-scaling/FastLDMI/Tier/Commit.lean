import FastLDMI.Tier.Disk

/-!
# Collecting all deferred fan changes into the skew packet

Retouching a branch never touches its hidden child arrays. Before a
fresh hub is chosen, the accumulated row is absorbed in a single pass.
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

def residualRow (h : V) (f : V → K) := f - Star.unitVec K h

def Disk.commit (d : Disk V K) (h : V) (f : V → K) :=
  {d with skew := spoke h (-(residualRow h f)) + d.skew}

section
omit [Fintype V] [Fintype U]

theorem row_zero (n : f h = 1) : residualRow h f h = 0 := by simp [residualRow,n]

theorem row_away (n : h ≠ i) (f : V → K) : residualRow h f i = f i := by
  simp [residualRow,Ne.symm n]

theorem row_fork (h : V) (f : V → K) : fork h (residualRow h f) = fan h f := by
  ext i j
  by_cases v : i = h
  · subst i
    by_cases t : h = j <;> simp [fork_cell,fan,residualRow,t]
  rw [fork_cell,fan,updateRow_ne v,one_apply,if_neg (Ne.symm v),add_zero]

theorem row_sub (s : Span C e) (n : e k = h) :
    residualRow h f ∘ e = residualRow k (f ∘ e) := by
  ext i
  simp [residualRow,Star.delta,← n,s.inj.eq_iff]

theorem fan_single (k : V) : fan k (Star.unitVec K k) = 1 := by
  ext i j
  by_cases v : i = k
  · subst i; simp [fan,Star.delta,one_apply]
  rw [fan,updateRow_ne v]

theorem star_sub (s : Span C e) (n : e k = h) :
    Star.unitVec K h ∘ e = Star.unitVec K k := by
  ext i
  simp [Star.delta,← n,s.inj.eq_iff]

theorem spoke_sub (s : Span C e) (n : e k = h) :
    (spoke h f).submatrix e e = spoke k (f ∘ e) := by
  ext i j
  simp [spoke,vecMulVec_apply,Star.delta,← n,s.inj.eq_iff]

theorem Disk.commit_pack (s : Span C e) (n : e k = h) :
    (d.commit h f).pack e a k = (d.pack e a k).add (residualRow k (f ∘ e)) := by
  have eq : (-(residualRow h f)) ∘ e = -(residualRow k (f ∘ e)) := by rw [← row_sub s n]; rfl
  have u : (spoke h (-residualRow h f) + d.skew).submatrix e e =
      spoke k (-residualRow k (f ∘ e)) + d.skew.submatrix e e := by
    rw [← eq,← spoke_sub s n]
    rfl
  simp only [commit,pack,Packet.add,u]

end

omit [Fintype V] in
theorem Sealed.collect (w : Sealed P P₀ Y C h q M l f d A N) :
    Holds P P₀ C h (d.commit h f) A M (Star.unitVec K h) := by
  refine ⟨w.held.start,w.held.mate,w.held.payment,w.held.hidden,w.held.sparse,?_,?_⟩
  · intro U _ _ e s j k b u
    rw [Disk.commit_pack s u]
    have n : (f ∘ e) k = 1 := by rw [Function.comp_apply,u,w.ready.1]
    apply (w.held.valid s j k b u).add (row_zero n) (l := 1) _ (by decide)
    have y := w.held.base s b u
    change d.base ∘ e = flipPrice ((d.pack e j k).source (d.low.q ∘ e)) {k} at y
    intro i t
    have m : k ≠ i := by rintro rfl; exact t (row_zero n)
    have g : h ≠ e i := by rw [← u]; exact fun y => m (s.inj y)
    change residualRow k (f ∘ e) i ≠ 0 at t
    rw [row_away m] at t
    change grow (flipPrice ((d.pack e j k).source (d.low.q ∘ e)) {k}) k 1 k ≤
      grow (flipPrice ((d.pack e j k).source (d.low.q ∘ e)) {k}) k 1 i
    rw [← y]
    have z := w.room _ (s.mem _) g t
    simp only [grow,if_neg (Ne.symm m),Function.comp_apply,u]
    omega
  intro U _ _ e s j k b u
  have n : (f ∘ e) k = 1 := by rw [Function.comp_apply,u,w.ready.1]
  rw [show (d.commit h f).base = d.base from rfl,w.held.effect s j k b u,
    Disk.commit_pack s u,star_sub s u,fan_single,basis_one]
  simp only [Table.act,Packet.apply,Packet.add_change (d.pack e j k) (r := residualRow k (f ∘ e)) (row_zero n),
    show (d.pack e j k).hub = k from rfl,row_fork,
    Matrix.one_mul,Matrix.mul_assoc]
  rfl

end
end FastLDMI.Tier
