import FastLDMI.Tier.Installed

/-! # Installing a new snapshot and verifying the sealed top -/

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


def freshDisk (h : V) (q : V → ℤ) (l : ℤ) (f : V → K) (u : Store V K) : Disk V K :=
  ⟨h,q,l,f,u,u.q,1,0,∅⟩

omit [Fintype V] [Fintype U] in
theorem fresh_pack (s : Span C e) (k : U) :
    (freshDisk h q l f u).pack e k k = Packet.start K k := by
  have y : (1 : Matrix V V K).submatrix e e = 1 := by
    ext i j
    simp [one_apply,s.inj.eq_iff]
  simp [freshDisk,Disk.pack,Packet.start,y]

omit [Fintype V] in
theorem Branch.file (w : Branch P₀ C h q M l f u.toBed N) (k : Cache P₀ Y C u N)
    (m : ∀ i, C i → P.mate i = P₀.mate i) (c : ∀ i, C i → P.pay i = P₀.pay i)
    (z : ∀ i, C i → P.offset i = P₀.offset i) (b : ∀ i, C i → ¬P.visible i) :
    File P P₀ Y C h q M l (freshDisk h q l f u) M N := by
  refine ⟨w,k,⟨w.center,m,c,b,fun _ _ _ _ _ => rfl,?_,?_⟩,w.center,w.positive,w.prices⟩
  · intro U _ _ e s i j r t
    have eq : e i = h := r
    have d := s.inj (eq.trans t.symm)
    subst i
    rw [fresh_pack s]
    exact Packet.start_valid ..
  intro U _ _ e s i j r t
  have eq : e i = h := r
  have d := s.inj (eq.trans t.symm)
  subst i
  rw [fresh_pack s,Packet.start_apply,star_sub s t,fan_single,basis_one]
  have pay : P.pay ∘ e = P₀.pay ∘ e := funext fun i => c _ (s.mem i)
  have off : ∀ i, P.offset (e i) = P₀.offset (e i) := fun i => z _ (s.mem i)
  simp only [Table.act,Book.tile,Matrix.one_mul,paired_eq s m,pay,off]
  rfl


namespace File
variable (w : File P P₀ Y C h q M l d A N)
include w

theorem parity (v : C i) : d.base h % 2 = d.base i % 2 := by
  classical
  let a : Subtype C := ⟨d.initial,w.linked.start⟩
  let b : Subtype C := ⟨h,w.center⟩
  have k := Installed.flip w.linked (Span.subtype C) (a := a) (k := b) rfl rfl
  have y (j : V) (p : C j) : d.base j % 2 = d.low.q j % 2 := by
    have u := congrFun k ⟨j,p⟩
    simp only [Function.comp_apply,flipPrice] at u
    split_ifs at u <;> omega
  rw [y h w.center,y i v,← w.old.parity i v,← w.old.parity h w.center]

theorem stem : Stem P C h q M l (Star.unitVec K h) d.base := by
  refine ⟨w.positive,w.center,?_,fun _ p => w.parity p,⟨by simp,?_⟩,w.price,?_,?_⟩
  · intro i p
    rw [w.linked.mate _ p]
    exact w.old.ordinary _ p
  · intro i p n
    by_cases e : h = i
    · rw [e]
    exact (n (by simp [e])).elim
  · intro U _ _ e s
    obtain ⟨a,b⟩ := s.fill _ w.linked.start
    obtain ⟨k,c⟩ := s.fill _ w.center
    rw [Installed.tile w.linked s b c]
    exact (w.linked.valid s a k b c).ordinary (w.old.base s)
  intro U _ _ e s k c
  obtain ⟨a,b⟩ := s.fill _ w.linked.start
  rw [← P.rise e d.base M k _ (w.price.view s c),Installed.tile w.linked s b c]
  exact (w.linked.valid s a k b c).preserve (w.old.base s) (w.old.good s b)
    w.old.positive w.positive

theorem sealed (g : ∀ i, C i → Z.owner i = some h) (k : Z.read h = some d) :
    Sealed P P₀ Z C h q M l (Star.unitVec K h) d A N := by
  refine ⟨w.stem,w.old,w.linked,?_,g,k⟩
  intro i p t n
  exact (n (by simp [t])).elim

theorem stored (g : ∀ i, C i → Z.owner i = some h) (k : Z.read h = some d)
    (u : Z.under h = Y) (x : Bed V K) (c : V → Twig V K) :
    Stored P Z C h q M (.fork l (Star.unitVec K h) x c) := by
  apply Stored.held (w.sealed g k)
  rw [u]
  exact w.children.stored

end File

end
end FastLDMI.Tier
