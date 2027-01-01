import FastLDMI.Tier.Atom

/-!
# Complete and partially sealed representations

Each ordinary branch remembers the arrays of the previous layer. A
sealed branch uses a directory entry for that layer, and stores only an
accumulator in the active tree. The inductive witness includes every
nested directory entry needed at opening time.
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

inductive Stored : Book V K → Bin V K → (V → Prop) → V → (V → ℤ) →
    Polar.Change V K → Twig V K → Prop where
  | point {P Y C h q M X L}
      (a : Atom P Y C M X L) (b : OrdinaryPoint (P.plain X) C h L) :
      Stored P Y C h q M .point
  | pair {P Y C h q M X L R J}
      (a : Atom P Y C M X L) (b : Pair (P.plain X) C h q L R J) :
      Stored P Y C h q M (.pair R J)
  | fork {P Y C h q M l f x A c} (b : Branch P C h q M l f x A)
      (kids : ∀ i, C i → Stored P Y (region C x.m (x.m i)) (x.m i) x.q A (c (x.m i))) :
      Stored P Y C h q M (.fork l f x c)
  | held {P P₀ Y C h q M l f d A N x c}
      (b : Sealed P P₀ Y C h q M l f d A N)
      (kids : ∀ i, C i → Stored P₀ (Y.under h) (region C d.low.m (d.low.m i))
        (d.low.m i) d.low.q N (d.low.nodes (d.low.m i))) :
      Stored P Y C h q M (.fork l f x c)

structure Cache (P : Book V K) (Y : Bin V K) (C : V → Prop)
    (x : Store V K) (M : Polar.Change V K) : Prop extends Sheet P C x.toBed M where
  stored : ∀ i, C i → Stored P Y (region C x.m (x.m i)) (x.m i) x.q M (x.nodes (x.m i))

namespace Stored
omit [Fintype V]
variable (a : Stored P Y C h q M t)
include a

theorem face : Cluster P C h q M := by
  cases a with
  | point y g => exact y.single g _
  | pair y g => exact y.pair g
  | fork b _ => exact b.face
  | held b _ => exact b.face

theorem positive {x : Bed V K} {c : V → Twig V K} (e : t = .fork l f x c) :
    0 < l := by
  subst t
  cases a with
  | fork b _ => exact b.positive
  | held b _ => exact b.positive

theorem congr (w : D = C) (u : Agrees C q r M N) : Stored P Y D h r N t := by
  subst D
  cases a with
  | point y g => exact .point (y.congr u) g
  | pair y g => exact .pair (y.congr u) (g.congr ⟨u.1,fun _ _ _ _ => rfl⟩)
  | fork b k => exact .fork (b.congr u) k
  | held b k => exact .held (b.congr u) k

theorem inside (p : C i) (v : Y.owner i = some j) : C j := by
  induction a generalizing i j with
  | point z _ | pair z _ => rw [z.openAt i p] at v; contradiction
  | fork b k ih => exact (ih i p ⟨p,rfl⟩ v).1
  | held b k _ => rw [b.owner _ p] at v; exact (Option.some.inj v) ▸ b.center

theorem separate {x : Bed V K} {c : V → Twig V K}
    (e : t = .fork l f x c) (mark : ∀ i, C i → Y.owner i = some h) :
    ∃ d P₀ A N, Sealed P P₀ Y C h q M l f d A N ∧
      Cache P₀ (Y.under h) C d.low N := by
  subst t
  cases a with
  | fork b k =>
    obtain ⟨i,p,n⟩ := b.split
    exact (n ((k i p).inside ⟨p,rfl⟩ (mark _ p)).2.symm).elim
  | held b k => exact ⟨_,_,_,_,b,b.old.low,k⟩

theorem regular {x : Bed V K} {c : V → Twig V K}
    (e : t = .fork l f x c) (mark : ¬∀ i, C i → Y.owner i = some h) :
    ∃ A, Branch P C h q M l f x A ∧ Cache P Y C ⟨x,c⟩ A := by
  subst t
  cases a with
  | fork b k => exact ⟨_,b,b.low,k⟩
  | held b _ => exact (mark b.owner).elim

end Stored

end
end FastLDMI.Tier
