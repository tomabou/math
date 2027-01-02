import NR53.SilentCostHidden
import NR53.SilentReadCross

/-! Charge both the union tree and the implicit header accesses. No whole directory is read. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Splice
open Front Panel Scope OrderTree
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m i j k : ℕ}
variable {x : I → X} {B : I → Data F} {N K J ℓ : I → ℕ}
  {V : I → Plate F} {D : I → Ids} {Q : I → Index} {Y : I → Stick F}
variable {S : I → Strip F}
open NR53.Front.Look
variable {E : I → Keys} {R : I → Reserve.Dir} {A : I → Mem ℕ} {P : I → ℕ}

theorem paid_exposed (s : Paid F x S T) (a : Paid F x E T)
    (d : Paid F x R T) (j : Paid F x J T)
    (e : ∀ i, (access (S i).1.1:ℝ) ≤ T i) :
    Paid F x (fun i => atKey (Look.exposed (S i) (E i) (R i)) (J i)) T := by
  have g : Budget T := fun i => (access_budget (fun j => (S j).1.1) i).trans (e i)
  have v := Fixed.var (F:=F) (X:=Header × ℕ)
  exact ((paid_present s a d j e).pair j).thenFixed
    (Fixed.by_test (v.fst.snd.fst.eq (.num 0))
      (v.snd.pair ((Fixed.num 0).pair (.bit false))) v.fst) g

theorem paid_header (b : Paid F x B T) (s : Paid F x S T) (a : Paid F x E T)
    (d : Paid F x R T) (k : Paid F x K T) (j : Paid F x J T)
    (e : ∀ i, (access (S i).1.1:ℝ) ≤ T i) (l : ∀ i, (K i:ℝ) ≤ T i) :
    Paid F x (fun i => header (B i) (Look.exposed (S i) (E i) (R i)) (K i) (J i)) T := by
  have g : Budget T := fun i => (access_budget (fun j => (S j).1.1) i).trans (e i)
  exact paid_exposed (J:=fun i => keyAt (B i) (R i) (K i) (J i))
    s a d (paid_key b d k j g l) e

/-! Resolving the parent uses the implicit header and an inverse rank lookup, without reading matrix entries. -/
section
variable {U : I → Tablet F}

theorem paid_card (b : Paid F x (fun i => Panel.dropGrid (B i)) T) (u : Paid F x U T)
    (k : Paid F x K T) (j : Paid F x J T)
    (e : ∀ i, (access (U i).1.1.1:ℝ) ≤ T i) (l : ∀ i, (K i:ℝ) ≤ T i) :
    Paid F x (fun i => card (asOffice (B i) (U i)) (K i) (J i)) T := by
  exact paid_header (B:=fun i => Panel.dropGrid (B i)) b u.fst u.snd.fst u.snd.snd.fst k j e l

theorem paid_boss (b : Paid F x (fun i => Panel.dropGrid (B i)) T) (u : Paid F x U T)
    (k : Paid F x K T) (j : Paid F x J T)
    (e : ∀ i, (access (U i).1.1.1:ℝ) ≤ T i) (l : ∀ i, (K i:ℝ) ≤ T i) :
    Paid F x (fun i => boss (asOffice (B i) (U i)) (K i) (J i)) T := by
  have a := paid_card (B:=B) b u k j e l
  exact paid_back u.fst a.snd.fst e

theorem paid_corrected (h : ∀ i, (B i).2.2.1 = shine (ℓ i) (V i))
    (b : Paid F x (fun i => Panel.dropGrid (B i)) T) (u : Paid F x U T)
    (r : Paid F x V T) (w : Paid F x ℓ T)
    (k : Paid F x K T) (j : Paid F x J T)
    (e : ∀ i, (lengthFee (U i).1 (ℓ i):ℝ) ≤ T i) (l : ∀ i, (K i:ℝ) ≤ T i) :
    Paid F x (fun i => corrected (asOffice (B i) (U i)) (K i) (J i)) T := by
  have f (i) := (length_parts (U i).1 (ℓ i)).1.trans (e i)
  have c := paid_card (B:=B) b u k j f l
  have a := paid_boss (B:=B) b u k j f l
  exact paid_adjust (B:=B) h b u.fst r w j a c.fst e

end

end NR53.Reserve.Splice
