import GMP.Near.Tiny.Answer

/-!
# Addresses for all owners and all numerical copies

Cut words are indexed by owner. The numerical masks are stored
consecutively, with the copy number changing fastest.
-/

namespace GMP.Near.Tiny

open GMP.Near.Micro GMP.Cost GMP.Queries.Digit GMP.Near.Fixed GMP.Reduction.ArrayCode

abbrev Batch (E : Type) := (E × Plan) × ℕ
abbrev Directory := Array ℕ × ℕ × Array ℕ

def owners (p : Plan) := p.2.1.1.2.1.size

variable {E : Type}

def num (v : Batch E) := owners v.1.2*v.2
def location (v : Batch E × ℕ) := (v.2/v.1.2,v.2%v.1.2)

def numFormula (E : Type) : Formula Bit (num (E := E)) := by fixed_formula
def ownerFormula : Formula Bit owners := by fixed_formula
def locationFormula (E : Type) : Formula Bit (location (E := E)) := by fixed_formula

def applyAt (k : ℕ) (g : Bins.Gate E) (v : Batch E × ℕ) :=
  Cost.bind ((locationFormula E).run v) fun p =>
    corrector k g ((v.1.1.1,v.1.1.2,p.1),p.2)

def buildCuts (k : ℕ) := Short.produce 0 ownerFormula (cutScan k).run
def buildMasks (k : ℕ) (g : Bins.Gate E) := Short.produce 0 (numFormula E) (applyAt k g)

def compile (k : ℕ) (g : Bins.Gate E) (v : Batch E) : Run Directory :=
  Fixed.both (fun z => buildCuts k z.1.2)
    (fun z => keep z.2 (buildMasks k g z)) v

theorem checkedApplyAt (k : ℕ) (g : Bins.Gate E) :
    Checked Bit (fun v => keep v (applyAt k g v)) := by
  have pre : Move Bit (fun z : (Batch E × ℕ) × ℕ × ℕ =>
      ((z.1.1.2,z.1.2),(z.1.1.1.1,z.1.1.1.2,z.2.1),z.2.2)) := by certify_cost
  have post : Move Bit (fun z : (ℕ × ℕ) × Copy E × ℕ =>
      ((((z.2.1.1.1,z.2.1.1.2.1),z.1.1),z.1.2),z.2.2)) := by certify_cost
  exact .bind (locationFormula E).check
    (.output (.input pre (.frame (checkedCorrector k g))) post)

theorem checkedCuts (k : ℕ) : Checked Bit (fun p => keep p (buildCuts k p)) :=
  Short.checkedProduce .index 0 ownerFormula (cutScan k).checked

theorem checkedMasks (k : ℕ) (g : Bins.Gate E) :
    Checked Bit (fun v => keep v (buildMasks k g v)) :=
  Short.checkedProduce .index 0 (numFormula E) (checkedApplyAt k g)

theorem checkedCompile (k : ℕ) (g : Bins.Gate E) :
    Checked Bit (fun v => keep v (compile k g v)) := by
  have marks : Checked Bit (fun v : Batch E => keep v (keep v.2 (buildMasks k g v))) := by
    have post : Move Bit (fun z : Batch E × Array ℕ => (z.1,z.1.2,z.2)) := by certify_cost
    exact .output (checkedMasks k g) post
  exact checkedBoth (checkedLeft (checkedRight (checkedCuts k))) marks

def word (d : Directory) (u : ℕ) := load d.1 u
def flags (d : Directory) (u l : ℕ) := load d.2.2 (u*d.2.1+l)

structure Compiled (k : ℕ) (p : Plan) (U : Short.Menu) (d : Directory) : Prop where
  cut : ∀ u < owners p, Compressed k (p,u) (word d u)
  mask : ∀ u < owners p, ∀ l < U.copies, Answers k (p,u) U l (flags d u l)

end GMP.Near.Tiny
