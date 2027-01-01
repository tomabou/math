import WLMI.Height.Binary
import WLMI.Height.CallSafety
import WLMI.Height.Staged
import WLMI.Generator.Weights.StageCall

/-! # The local programs, their height estimates and staged generation

The solver uses the original initial specialization and initializes safely
by the totalized inverse convention. The optional rejected-start version
is included here separately with its own generation proof.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

mirror_code WLMI.Height.Test.openedCode
stage_code WLMI.Height.Test.openedCode

/-! ## Paths through the compiled calls

The edges record actual outputs of the bounded programs, on arbitrary
random tapes. Descent follows the message delivered to a recursive child.
A return follows a round run on the saved parent, with unrestricted child
code. This overapproximates the possible histories of retained matrices.
-/
noncomputable section
namespace WLMI.Height
open Matrix Function WLMI.Gauss WLMI.Flag WLMI.Skin WLMI.Model WLMI.Model.Build WLMI.LV

variable {K : Type} [Field K] [DecidableEq K] {N r R u n b l : ℕ}

inductive ProgramPath (U V : Mat K r N) (R : ℕ) (s : Alphabet K u) :
    Alphabet K u → Dictionary K R → Prop
  | start {t : ℕ} (T : Kit K N r t) (hr : r ≤ R) (w : Wt N) (v : Vec (Word u) N)
      {y : Alphabet K u × Pack K N R × Wt N}
      (he : ((randomize (Skin.Final.startCode T R)).run (s,U,V,w) v).1 = y) :
      ProgramPath U V R s y.1 (.pack y.2.1)
  | permute {n : ℕ} {z : Alphabet K u} {A : Pack K n R}
      (h : ProgramPath U V R s z (.pack A)) (e : Fin n ≃ Fin n) :
      ProgramPath U V R s z (.pack (Skin.restrict A e))
  | down {n m t : ℕ} {x : Skin.Message K (n+m) R u}
      (h : ProgramPath U V R s x.1 (.pack x.2.1)) (T : Kit K (n+m) R t)
      (v : Vec (Word u) (n+m)) {y : Skin.Message K n R u}
      (he : ((randomize (Test.sendWCode T)).run x v).1 = some y) :
      ProgramPath U V R s y.1 (.pack y.2.1)
  | up {n m t a : ℕ} {x : Skin.Message K (n+m) R u}
      (h : ProgramPath U V R s x.1 (.pack x.2.1)) (T : Kit K (n+m) R t)
      (hl : Selects T.lens) (i : Fin (n+m)) (L : Lookup K n m a)
      (p : Skin.Call K n R u) (q e : ℕ) (v : (Local.wideCall T i L p q e).Space) :
      ProgramPath U V R s x.1 (.pack ((Local.wideCall T i L p q e).run x v).1.1)
  | switch {n : ℕ} {z : Alphabet K u} {A : Pack K n R}
      (h : ProgramPath U V R s z (.pack A)) :
      ProgramPath U V R s z (.dense (view A))
  | relabel {n : ℕ} {z : Alphabet K u} {D : Family K n}
      (h : ProgramPath U V R s z (.dense D)) (e : Fin n ≃ Fin n) :
      ProgramPath U V R s z (.dense (label e D))
  | project {n m t : ℕ} {x : Flag.Message K (n+m) u}
      (h : ProgramPath U V R s x.1 (.dense x.2.1)) (T : Glass K (n+m) t)
      (v : Vec (Word u) (n+m)) {y : Flag.Message K n u}
      (he : ((randomize (Flag.offerCode T)).run x v).1 = y) :
      ProgramPath U V R s y.1 (.dense y.2.1)
  | lift {n m t : ℕ} {x : Flag.Message K (n+m) u}
      (h : ProgramPath U V R s x.1 (.dense x.2.1)) (T : Glass K (n+m) t)
      (p : Flag.Call K n u) (q e : ℕ) (v : (Local.denseCall T p q e).Space) :
      ProgramPath U V R s x.1 (.dense ((Local.denseCall T p q e).run x v).1.1)

variable {g : Gauge K} {U V : Mat K r N} {s z : Alphabet K u}

theorem ProgramPath.bound {D : Dictionary K R} (h : ProgramPath U V R s z D)
    (hu : Table g U b) (hv : Table g V b) (hs : Letters g (letter s) l) :
    z = s ∧ D.ok g l (inputBudget b l N r R g.loss) := by
  induction h with
  | start T hr w v he =>
    subst_vars
    refine ⟨?_,PackOK.startAll T v hu hv hs hr⟩
    have hz := ((Skin.Final.startCode T R).spec ((s,U,V,w),v)).1
    exact congrArg Prod.fst hz
  | permute _ e ih => exact ⟨ih.1,PackOK.permute ih.2 e⟩
  | @down _ _ _ x _ T v y he ih =>
    have hh := Test.safe_sendW T (x:=x) ih.2 (ih.1.symm ▸ hs) v y he
    exact ⟨hh.1.trans ih.1,hh.2⟩
  | @up _ _ _ _ x _ T hl i L p q e v ih =>
    exact ⟨ih.1,Local.wideCallSafe T i L p q e (z:=x) ih.2 (ih.1.symm ▸ hs) hl v⟩
  | switch _ ih => exact ⟨ih.1,PackOK.dense ih.2⟩
  | relabel _ e ih => exact ⟨ih.1,DenseOK.permute ih.2 e⟩
  | @project _ _ _ x _ T v y he ih =>
    subst y
    refine ⟨?_,Local.denseOfferSafe T (z:=x) ih.2 (ih.1.symm ▸ hs) v⟩
    have hz := ((Flag.offerCode T).spec (x,v)).1
    exact (congrArg Prod.fst hz).trans ih.1
  | @lift _ _ _ x _ T p q e v ih =>
    exact ⟨ih.1,Local.denseCallSafe T p q e (z:=x) ih.2 (ih.1.symm ▸ hs) v⟩

theorem ProgramPath.padded {x : Dummy.Points r} {D : Dictionary K R}
    (h : ProgramPath (Matrix.of (Dummy.side true x U)) (Matrix.of (Dummy.side false x V))
      R s z D) (hu : Table g U b) (hv : Table g V b) (hs : Letters g (letter s) l) :
    D.ok g l (inputBudget b l (Dummy.size r N) r R g.loss) :=
  (h.bound (hu.dummy true x) (hv.dummy false x) hs).2

/-- The dense table, or the represented table together with both factors
and the vector of mixing coefficients. -/
def Dictionary.each (P : K → Prop) : Dictionary K R → Prop
  | .pack A => (∀ i j, P (side (view A) A.1 i j)) ∧
      (∀ i j, P (A.2.1 i j)) ∧ (∀ i, P (A.2.2 i))
  | .dense D => ∀ i j, P (D i j)

def singleEntry (x : K) := Matrix.of (fun _ _ : Unit => x)

omit [DecidableEq K] in
theorem Dictionary.ok.each {P : K → Prop} {D : Dictionary K R}
    (h : D.ok g l b) (hp : ∀ x, Table g (singleEntry x) (b+l) → P x) :
    D.each P := by
  have he {ι α : Type} {A : Matrix ι α K} (ha : Table g A b) (i : ι) (j : α) :
      P (A i j) := by
    obtain ⟨d,hd,hb,hm⟩ := ha.relax (Nat.le_add_right b l)
    exact hp _ ⟨d,hd,hb,fun _ _ => hm i j⟩
  cases D with
  | dense D => exact fun i j => he (DenseOK.table h) i j
  | pack A =>
    obtain ⟨hx,hy⟩ := PackOK.entries h
    refine ⟨he hx,he hy,?_⟩
    intro i
    obtain ⟨d,hd,hs,hm⟩ := (show PackOK g l b A from h).2
    exact hp _ ((show Table g (singleEntry (A.2.2 i)) l from
      ⟨d,hd,hs,fun _ _ => hm i⟩).relax (Nat.le_add_left l b))

variable {M F : Mat ℚ r N}

/-- Uniform reduced numerators and denominators on all compiled paths. -/
theorem ProgramPath.reduced {s z : Alphabet ℚ u} {D : Dictionary ℚ R}
    (h : ProgramPath M F R s z D) (hs : Letters rational (letter s) l) :
    D.each (fun x => WeightBits.Height x
      (inputBudget (History.matrixBits M F) l N r R 0 + l)) := by
  obtain ⟨hu,hv⟩ := inputTables M F
  exact (h.bound hu hv hs).2.each fun _ ht => ((rational_table _).mp ht).reduced () ()

namespace Ticket
open WLMI.Uniform
variable {a : ℕ} (c : Fin (a+1) → ℕ)
local instance pathIrred : Fact (Irreducible (Equation.rational c)) :=
  ⟨Equation.irreducible c (Nat.succ_pos a)⟩

variable [DecidableEq (FieldOf c)]

/-- Every rational coordinate on the third method, including a rejected
round that leaves the parent dictionary unchanged. -/
theorem compiled (hc : ∀ i, c i < 2^(3*(a+1))) {z : Alphabet (FieldOf c) u}
    {D : Dictionary (FieldOf c) R}
    (h : ProgramPath (M.map (algebraMap ℚ (FieldOf c))) (F.map (algebraMap ℚ (FieldOf c)))
      R (alphabet c u) z D) :
    let L := a*(3*(a+1)+2+1)+(a+1)
    let j := u*(3*(a+1)+2+1)+u
    let B := inputBudget (History.matrixBits M F) j N r R L + j
    D.each (fun x => ∀ k, WeightBits.Height
      ((Equation.has_basis c (Nat.succ_pos a)).choose.repr x k)
        ((a+1)*(B+a*(3*(a+1)+2+1)+(a+1)))) := by
  obtain ⟨hu,hv⟩ := inputTables M F
  have hd := (h.bound (liftInput c hc hu) (liftInput c hc hv) (sampled c hc u)).2
  exact hd.each fun _ ht k => coordHeight c hc ht () () k

end Ticket
end WLMI.Height
end
