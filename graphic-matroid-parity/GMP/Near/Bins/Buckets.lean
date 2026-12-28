import GMP.Near.Bins.Code

/-!
# The direct bin directory and the sorted occurrence array
-/

namespace GMP.Near.Bins

open GMP.Cost GMP.Shell GMP.Queries.Digit GMP.Near.Fixed GMP.Reduction.ArrayCode

abbrev Basis := File × Prepared
abbrev Depot := Basis × Groups

def digit (z : Basis × ℕ) :=
  let s := z.1.1
  let a := z.1.2
  let i := z.2
  let u := owner s i
  let lo := first a u
  let w := width s a u
  let p := parts s
  let x := (Cascade.inverseAt a.2.1.2 i-lo)/w
  let y := (Cascade.inverseAt a.2.2.1.2 i-lo)/w
  let z := (Cascade.inverseAt a.2.2.2.1.2 i-lo)/w
  let q := (Cascade.inverseAt a.2.2.2.2.2 i-lo)/w
  join (volume s) u (join p (join p (join p x y) z) q)

theorem digit_eq (s : File) (a : Prepared) (i : ℕ) : digit ((s,a),i) = code s a i := rfl

def countFormula : Formula Bit (fun z : Basis => entries z.1) := by fixed_formula

def binsFormula : Formula Bit (fun z : Basis => bins z.1) := by fixed_formula

def digitFormula : Formula Bit (fun z : Basis × ℕ => code z.1.1 z.1.2 z.2) :=
  show Formula Bit digit from by fixed_formula

def buckets := directory countFormula binsFormula digitFormula

def build (s : File) : Run Depot :=
  Cost.bind (prepare s) fun a => keep (s,a) (buckets (s,a))

theorem checkedBuckets : Checked Bit (fun z => keep z (buckets z)) :=
  checkedDirectory countFormula binsFormula digitFormula

theorem checkedBuild : Checked Bit build := .pipe checkedPrepare checkedBuckets

structure Stock (z : Depot) : Prop where
  good : Good z.1.1
  ready : Ready z.1.1 z.1.2
  grouped : Grouped (entries z.1.1) (bins z.1.1) (code z.1.1 z.1.2) z.2

theorem buckets_spec : ∃ C, ∀ x : Basis, Good x.1 → Ready x.1 x.2 →
    Grouped (entries x.1) (bins x.1) (code x.1 x.2) (buckets x).1 ∧
    (buckets x).2 ≤ C*(entries x.1+bins x.1+1) := by
  obtain ⟨C,h⟩ := directory_spec countFormula binsFormula digitFormula
  exact ⟨C,fun x good ready => h x (ready.code_lt good)⟩

theorem build_spec : ∃ C, ∀ s, Good s →
    let z := build s
    z.1.1.1 = s ∧ Stock z.1 ∧ z.2 ≤ C*(size s+bins s+1) := by
  obtain ⟨A,pr⟩ := prepare_spec
  obtain ⟨B,bu⟩ := buckets_spec
  refine ⟨A+B+1,?_⟩
  intro s hs
  obtain ⟨r,cost⟩ := pr s hs
  obtain ⟨g,time⟩ := bu (s,(prepare s).1) hs r
  simp only at time
  refine ⟨rfl,⟨hs,r,g⟩,?_⟩
  have a := cost.trans (Nat.mul_le_mul_left A (show size s+1 ≤ size s+bins s+1 by omega))
  have b := time.trans (Nat.mul_le_mul_left B
    (show entries s+bins s+1 ≤ size s+bins s+1 by unfold size; omega))
  simp only [build,Cost.bind,keep,Nat.add_mul,Nat.one_mul]
  omega

end GMP.Near.Bins
