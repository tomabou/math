import GMP.Near.Tiny.Install
import GMP.Near.Catalog.Ask

/-!
# A checked tiny-list implementation of the joint catalog
-/

namespace GMP.Near.Tiny

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode

variable {E : Type} {k : ℕ}

abbrev Params := ℕ × Shape

def launch (k : ℕ) (v : Params × Graph × Bins.Depot) :=
  setup k (seed v.1.1 v.1.2 v.2.1 v.2.2)

theorem checkedLaunch (k : ℕ) : Checked Bit (fun v => keep v (launch k v)) := by
  have pre : Move Bit (fun v : Params × Graph × Bins.Depot =>
      seed v.1.1 v.1.2 v.2.1 v.2.2) := by
    unfold seed
    certify_cost
  have post : Move Bit (fun v : SeedData × Tape =>
      (((v.1.2.1.1,v.1.1),v.1.2.2),v.2)) := by
    certify_cost
  exact .output (.input pre (checkedSetup k)) post

def catalog (k : ℕ) (rev : Bool) (a : Bins.Access E) (g : Bins.Gate E) :
    Catalog.Local E Params Tape Register Short.Columns where
  setup := launch k
  inspect := checkedLaunch k
  install := install k g
  active := checkedInstall k g
  discard v := ret (close v)
  close := .value moveClose
  small := direct k rev a

def ledger (k : ℕ) (y : Bins.Feed) (z : Bins.Depot) (d : Shape) (x : Kit) (C F : ℕ) :
    Catalog.Ledger E Tape Register where
  stored _ S v := Stable d x S v
  valid U c S w := Present d x w.1 ∧ Certified k y z c U w.1 ∧ Stable d x S (close w)
  money := charge d x C
  credit w := charge d x C (close w)
  fee := F
  previous _ _ _ _ ok step := ok.later step
  later _ _ _ _ _ ok step := ⟨ok.1,ok.2.1,ok.2.2.later step⟩

theorem stop_law (k : ℕ) (rev : Bool) (a : Bins.Access E) (g : Bins.Gate E)
    (y : Bins.Feed) (z : Bins.Depot) (d : Shape) (x : Kit) (C F : ℕ) :
    Catalog.StopLaw (catalog k rev a g) (ledger k y z d x C F) := by
  intro U c S v ok
  exact ⟨ok.2.2,Nat.zero_add _ |>.le⟩

end GMP.Near.Tiny
