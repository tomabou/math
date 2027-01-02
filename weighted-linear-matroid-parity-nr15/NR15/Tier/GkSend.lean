import NR15.Tier.GgCloth

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir
open Contacts Finset
variable {n k : ℕ} {B Y : Fin k → Finset (Fin n)} {M : Finset (Fin n)}
  {i j : Fin k} {S T : Finset (Fin n)} {x y : Option (Fin k)}
open NR53.Branched
variable {F : Type} [Field F]
variable {u : Supply F} {t p : ℕ} {a b : Fin n}

open Rescan.Period Rescan.Period.Partition Finset Phys Wedge Wedge.Recover
open scoped Classical
variable {L D : Set (Fin n)} {part : Rescan.Period.Partition n}

open Wedge.Spin Wedge.Spin.Deferred Wedge.Spin.Deferred.Nested Book.Double
variable [DecidableEq F] {h : Plan n u} {π σ f : Fin n → ℤ}
variable {A₀ A₁ : (Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F))} {P R : FamilyOut F (Fin n)} {Q : (Tagged F (Fin n) (Fin n))}
  {Θ : Fin n → (Tagged F (Fin n) (Fin n))} {d : Option (Fin u.1.2.1)}

open Skew Matrix

variable {A : Form F (Fin n → F)} {v : Fin n → F}
  {d₀ : Fin n → Option (Fin u.1.2.1)}
  {w : Fin u.1.2.1}
variable {l : ℤ} {root : Fin n → Fin n} {hv : v a = 1}


variable {z : Fin n → F} {r b₀ : ℤ}
namespace Context
variable (c : Context h t part L P A₀ Θ d₀)
include c

theorem shot (hv : v a = 1) {y : Labels.Return F} {x : Mem F}
    (q : Book.responseTo
      (onSet (ports part f A) (part.active L) (atPrice f a v) a v A
        (fun i : part.Tops => Θ i.val)) a x y) :
    Book.responseTo (physical L (A₀.trans (liftAt A a v hv)) (installed P f A a v)) a x y := by
  have tie : matrixForm (stage part f A).form = exactForm f A := rfl
  rw [installed_onSet (R:=ports part f A) (f:=v) (j:=a)
    (d₀:=atPrice f a v) f tie rfl] at q
  obtain ⟨⟨w,d,y,s,u,e⟩,o,l⟩ := q
  obtain ⟨z,t,b,rfl,j⟩ := e
  obtain ⟨h,X,g⟩ := c.glued.sound b
  refine ⟨⟨w,d,_,s,u,⟨z,t,h,rfl,j⟩,X,g.nodup,g.inside,g.labels,g.central,?_⟩,o,l⟩
  rw [g.equation]
  rfl

end Context

theorem earlier {σ' : Fin n → ℤ} (v : Matches u (t+1) L π σ) (e : Matches u (t+1) L (stretch f a l) σ')
    (q : Query π σ a L r b₀ z) : Query f σ' a L (r+l) b₀ z := by
  refine ⟨q.nonzero,?_⟩
  intro i y
  obtain ⟨d,g,h,c⟩ := q.supported i y
  have o := (e i d).1.symm.trans ((v i d).1.trans h)
  rw [stretch,ite_eq_right g.symm] at o
  exact ⟨d,g,by omega,(e i d).2.symm.trans ((v i d).2.trans c)⟩

theorem current (v : Matches u t L f σ) (q : Query f σ a L r b₀ z) :
    Query (payline u t) (voice u) a L r b₀ z := by
  refine ⟨q.nonzero,?_⟩
  intro i y
  obtain ⟨d,g,h,c⟩ := q.supported i y
  exact ⟨d,g,(v i d).1.trans h,(v i d).2.trans c⟩

end NR53.Recovery.Mid.Fir

