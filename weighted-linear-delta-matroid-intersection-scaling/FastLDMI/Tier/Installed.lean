import FastLDMI.Tier.Commit
import FastLDMI.Tier.Stored

/-! # Certificates for a packet with its fan fully collected -/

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

abbrev Installed (P P₀ : Book V K) (C : V → Prop) (h : V) (d : Disk V K)
    (A M : Polar.Change V K) :=
  Holds P P₀ C h d A M (Star.unitVec K h)


omit [Fintype V] [Fintype U] [DecidableEq U] [DecidableEq V] [Field K] in
theorem paired_eq (s : Span C e) (a : ∀ i, C i → P.mate i = P₀.mate i) :
    P.paired e = P₀.paired e := by
  funext J
  simp only [Input.paired,fun i => a _ (s.mem i)]

omit [Fintype V]

theorem installed_iff (s : Span C e) (n : e k = h) (j : U)
    (a : ∀ i, C i → P.mate i = P₀.mate i) (b : ∀ i, C i → P.pay i = P₀.pay i) :
    P.tile e d.base M =
        ((d.pack e j k).apply (P₀.tile e d.low.q A)).act
          (basis (fan k (Star.unitVec K h ∘ e))) ↔
    (∑ i, P.offset (e i)) = (∑ i, P₀.offset (e i)) + (d.pack e j k).offset (d.low.q ∘ e) ∧
    d.base ∘ e = (d.pack e j k).target (d.low.q ∘ e) ∧
    block e M = (d.pack e j k).change * block e A := by
  rw [star_sub s n,fan_single,basis_one]
  have y : P.pay ∘ e = P₀.pay ∘ e := funext fun i => b _ (s.mem i)
  simp only [Table.act,Packet.apply,Book.tile,Matrix.one_mul,y,paired_eq s a,Table.mk.injEq,
    true_and]
  refine and_congr_left' ⟨fun z => ?_,fun z => ?_⟩
  · have p := congrFun z ∅
    omega
  funext J
  omega

namespace Installed
variable (w : Installed P P₀ C h d A M)
include w

theorem effect (s : Span C e) (m : e a = d.initial) (n : e k = h) :
    block e M = (d.pack e a k).change * block e A :=
  ((installed_iff s n a w.mate w.payment).mp (Holds.effect w s a k m n)).2.2

theorem tile (s : Span C e) (m : e a = d.initial) (n : e k = h) :
    P.tile e d.base M = (d.pack e a k).apply (P₀.tile e d.low.q A) := by
  rw [Holds.effect w s a k m n,star_sub s n,fan_single,basis_one]
  simp [Table.act]

theorem flip (s : Span C e) (m : e a = d.initial) (n : e k = h) :
    d.base ∘ e = flipPrice (flipPrice (d.low.q ∘ e) {a}) {k} :=
  Holds.base w s m n

theorem congr (z : Agrees C q r M N) : Installed P P₀ C h d A N :=
  Holds.congr w z

end Installed

structure File (P P₀ : Book V K) (Y : Bin V K) (C : V → Prop) (h : V) (q : V → ℤ)
    (M : Polar.Change V K) (l : ℤ) (d : Disk V K) (A N : Polar.Change V K) : Prop where
  old : Branch P₀ C d.initial d.first A d.length d.row d.low.toBed N
  children : Cache P₀ Y C d.low N
  linked : Installed P P₀ C h d A M
  center : C h
  positive : 0 < l
  price : Shift C h d.base q l

theorem Sealed.file (w : Sealed P P₀ Y C h q M l f d A N)
    (y : Cache P₀ (Y.under h) C d.low N) :
    File P P₀ (Y.under h) C h q M l (d.commit h f) A N :=
  ⟨w.old,y,w.collect,w.center,w.positive,w.prices⟩

end
end FastLDMI.Tier
