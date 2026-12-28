import GMP.Shell.Records
import GMP.Shell.Registry
import GMP.Shell.Closures

/-!
# The frozen root-table setup

Given the final physical levels and scanning order, compute the complete
row array, one real-label decoration per direct record, the central
query pairs, and both directories used during realization and closure.
-/

namespace GMP.Shell

open GMP.Cost GMP.Reduction.ArrayCode

abbrev Bundle := Registry × Siblings × Groups

def staged (p : Run (Array Meta)) (q : Array Meta → Run Registry)
    (r : Array Meta → Run Siblings) (s : Array Meta → Run Groups) : Run Bundle :=
  Cost.bind p fun raw =>
  Cost.bind (q raw) fun z =>
  Cost.bind (r z.1) fun alternatives =>
  Cost.bind (s z.1) fun closures =>
  ret (z,alternatives,closures)

def setup (a : Layout.Table) (scan : Array ℕ) (m ℓ h : ℕ) : Run Bundle :=
  staged (Layout.records a m ℓ) (fun raw => registry ((m,h),raw))
    (fun rows => Siblings.build rows scan) Closures.build

section Syntax

variable {F E : Type} [Field F] [DecidableEq F] {a : E → Layout.Table}
  {scan : E → Array ℕ} {m ℓ h : E → ℕ}

theorem checkedStaged (p : E → Run (Array Meta)) (q : E → Array Meta → Run Registry)
    (r : E → Array Meta → Run Siblings) (s : Array Meta → Run Groups)
    (hp : Checked F (fun z => keep z (p z)))
    (hq : Checked F (fun z : E × Array Meta => keep z.1 (q z.1 z.2)))
    (hr : Checked F (fun z : E × Registry => keep z (r z.1 z.2.1)))
    (hs : Checked F (fun z : (E × Registry) × Siblings => keep z (s z.1.2.1))) :
    Checked F (fun z => keep z (staged (p z) (q z) (r z) s)) :=
  .pipe hp (.pipe hq (.pipe hr (.pipe hs (.value (.comp .assoc .assoc)))))

theorem checkedSetup (ha : View F a) (hs : View F scan) (hm : View F m)
    (hl : View F ℓ) (hh : View F h) :
    Checked F (fun z => keep z (setup (a z) (scan z) (m z) (ℓ z) (h z))) := by
  have prep : Move F (fun z : E × Array Meta => (z.1,(m z.1,h z.1),z.2)) :=
    .comp (.split (.save (.pair .index .index) (.pair hm hh)) .arg) .assoc
  have second : Checked F (fun z : E × Array Meta =>
      keep z.1 (registry ((m z.1,h z.1),z.2))) := .input prep (.frame checkedRegistry)
  have third := Siblings.checkedBuild (E := E × Registry)
    (.fst (.snd .arg)) (.comp (.fst .arg) hs)
  have fourth := Closures.checkedBuild (E := (E × Registry) × Siblings) (F := F)
    (.fst (.snd (.fst .arg)))
  exact checkedStaged (fun z => Layout.records (a z) (m z) (ℓ z))
    (fun z raw => registry ((m z,h z),raw)) (fun z rows => Siblings.build rows (scan z))
    Closures.build (Layout.checkedRecords ha hm hl) second third fourth

end Syntax

structure Prepared (a : Layout.Table) (scan : Array ℕ) (m ℓ h : ℕ)
    (raw : Array Meta) (z : Bundle) : Prop where
  physical : Layout.Built a m ℓ raw
  rows : Listed raw m h z.1
  siblings : Siblings.Listed z.1.1 scan z.2.1
  closures : Closures.Listed z.1.1 z.2.2

variable {a : Layout.Table} {scan : Array ℕ} {m ℓ h : ℕ} {raw : Array Meta} {z : Bundle}

theorem staged_spec (p : Run (Array Meta)) (q : Array Meta → Run Registry)
    (r : Array Meta → Run Siblings) (s : Array Meta → Run Groups) (pos : 0 < a.size)
    (c₀ : Layout.Built a m ℓ p.1 ∧ p.2 ≤ 44+101*a.size+121*m)
    (c₁ : ∀ t, Listed t m h (q t).1 ∧ (q t).2 ≤ 19+104*t.size)
    (c₂ : ∀ t, 0 < t.size → Siblings.Listed t scan (r t).1 ∧
      (r t).2 ≤ 40+116*t.size+94*scan.size)
    (c₃ : ∀ t, 0 < t.size → Closures.Listed t (s t).1 ∧ (s t).2 ≤ 31+107*t.size) :
    Prepared a scan m ℓ h p.1 (staged p q r s).1 ∧
    (staged p q r s).2 ≤ 138 + 651*a.size + 671*m + 94*scan.size := by
  obtain ⟨physical,cost⟩ := c₀
  obtain ⟨rows,rc⟩ := c₁ p.1
  have len := physical.size
  have dim := rows.rows
  obtain ⟨alts,ac⟩ := c₂ (q p.1).1.1 (by omega)
  obtain ⟨closed,cc⟩ := c₃ (q p.1).1.1 (by omega)
  exact ⟨⟨physical,rows,alts,closed⟩,by simp only [staged,Cost.bind,ret]; omega⟩

theorem setup_spec (fit : Layout.Fits a m ℓ) (scan : Array ℕ) (h : ℕ) :
    Prepared a scan m ℓ h (Layout.records a m ℓ).1 (setup a scan m ℓ h).1 ∧
    (setup a scan m ℓ h).2 ≤ 138 + 651*a.size + 671*m + 94*scan.size :=
  staged_spec (a := a) (m := m) (ℓ := ℓ) (scan := scan) (h := h)
    (Layout.records a m ℓ) (fun raw => registry ((m,h),raw))
    (fun rows => Siblings.build rows scan) Closures.build
    (by have := fit.slots; omega) (Layout.records_spec fit) (fun t => registry_spec t m h)
    (fun t => Siblings.build_spec t scan) Closures.build_spec

theorem Prepared.dim (p : Prepared a scan m ℓ h raw z) :
    z.1.1.size = 2*(a.size+m) ∧ z.1.2.1.size = 2*(a.size+m) := by
  simp only [p.rows.rows,p.rows.labels,p.physical.size,and_self]

end GMP.Shell
