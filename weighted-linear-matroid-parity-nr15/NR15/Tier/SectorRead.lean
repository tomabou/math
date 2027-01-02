import NR15.Tier.WireCuts
import NR15.Tier.SectorInterior
import NR15.Tier.SectorOutput

/-! Decode the slice using the old numerical print routines. All
array accesses beyond a local-to-global address are old global reads. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Sector
open NR53 NR53.Phys NR53.Skew Classical Matrix Finset NR53.Front
open NR53.Phys.Bands NR53.Phys.Bands.Level
variable {F E V : Type} [Field F] [DecidableEq F] [Fintype V] [Fintype E] [DecidableEq V]
  {n p r h : ℕ} {x : Cabinet F} {j : Fin n}
  {T : Board F (Fin n) E V} {D : Trail V} {root : Fin n → Fin n}
  {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F} {g : E → Key n}
  {f : Fin p × Bool ↪ Fin n} {d : Fin h ↪ Option E}
  {a : Fin p × Bool ≃ Fin (2*p)} {m : Mem ℕ × Mem ℕ}
  {w : Fin p → ℤ} {J : Selection p} {A : Mat F r p}

def spot (x : Cabinet F) (T : Board F (Fin n) E V) (g : E → Key n)
    (f : Fin p × Bool ↪ Fin n) (d : Fin h ↪ Option E) :=
  Print.address x T g ∘ send (T.finish (evalAt n x.1.1.1.2) 0) f d

abbrev localAtPrice (x : Cabinet F) (T : Board F (Fin n) E V)
    (f : Fin p × Bool ↪ Fin n) (d : Fin h ↪ Option E) :=
  localTable T (evalAt n x.1.1.1.2) f d

structure Codes (x : Cabinet F) (g : E → Key n) (d : Fin h ↪ Option E)
    (b : Mem ℕ) : Prop where
  existsList : ∃ (v : Fin (directory x).1 ≃ E) (k : Fin h → Fin (Print.file x).1),
    Print.Full x g v ∧ (∀ i, d i = Print.order v (k i)) ∧ ∀ i, b i.val = (k i).val

variable (c : Print.Effective x T D g root M) (q : Owned T (currentPin n x) j f d)
  {b : Mem ℕ}
include c q

theorem reads (bl : ∀ i k, currentPin n x i = currentPin n x k → entries n x i k = 0)
    (a₁ : ∀ i, m.2 (a i).val = (f i).val) (a₂ : Codes x g d b)
    (s : (localAtPrice x T f d).Interior (localTrail T (evalAt n x.1.1.1.2) f d D) A J w) :
    Reads m (h,b,Print.file x) (localAtPrice x T f d) (spot x T g f d) a := by
  obtain ⟨v,k,t,r,z⟩ := a₂.existsList
  have aux (e : Fin h) (u : Bool) :
      spot x T g f d ((localAtPrice x T f d).names.extra e u) =
        Print.arm (Print.file x) (b e.val) u := by
    change Print.address _ _ _ ((Print.book x T).names.extra (d e)
      ((Print.book x T).turn (d e) u)) = _
    rw [r,z]
    exact c.arm t _ _
  have toll (i : Places p h) :
      Print.fee (Print.file x) (spot x T g f d i) = (localAtPrice x T f d).fee i :=
    c.toll (send (T.finish (evalAt n x.1.1.1.2) 0) f d i)
  refine ⟨?_,aux,toll,?_,?_,?_⟩
  · intro i
    rw [a₁]
    exact Print.nameLeg (T:=T) (x:=x) (g:=g) _
  · intro e
    change Print.len (Print.file x) (b e.val) = (localAtPrice x T f d).cuts.len e
    rw [Print.len,← aux e false,← aux e true,toll,toll]
    exact (congrArg Int.toNat (s.fits.raised e)).trans (Int.toNat_natCast _)
  · intro e i
    change Print.member (Print.file x) (b e.val) (spot x T g f d i) = true ↔
      send (T.finish (evalAt n x.1.1.1.2) 0) f d i ∈ (Print.book x T).cuts.part (d e)
    rw [r,z]
    exact c.member t (k e) _
  · intro i l
    exact (c.value _ _).trans (q.no_contact c.valid _ bl i l)

theorem sheet (bl : ∀ i k, currentPin n x i = currentPin n x k → entries n x i k = 0)
    (a₁ : ∀ i, m.2 (a i).val = (f i).val) (a₂ : Codes x g d b)
    (s : (localAtPrice x T f d).Interior (localTrail T (evalAt n x.1.1.1.2) f d D) A J w)
    (o : Roll.Order J r m.1 a) (basis : CompletePairs A J) :
    let B : NR53.Bundle F := realize ((r,p),m,h,b,Print.file x)
    NR53.Sheet A w J B.a B.d := by
  obtain ⟨l,u⟩ := o.lines
  have y := reads c q bl a₁ a₂ s
  change NR53.Sheet A w J
    (asMat (r+h+h) (p+h) (tableOut r p m (h,b,Print.file x)))
    (Phase.readTree (r+h+h) (treeOut r m (h,b,Print.file x)))
  rw [y.matrix u o,y.dual u]
  exact s.sheet basis l

end NR15.Tier.Sector
