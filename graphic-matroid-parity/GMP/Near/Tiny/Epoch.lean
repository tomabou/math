import GMP.Near.Tiny.Setup

/-!
# Installing and dropping a numerical epoch
-/

namespace GMP.Near.Tiny

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode

abbrev Spec (E : Type) := (E × Bins.Cuts) × ℕ

variable {E : Type}

def retain (v : Shelf) : Kit := (v.1,v.2.1)
def close (v : Register) : Tape := (retain v.1,v.2)

def installation (v : Spec E × Tape) : Batch E :=
  ((v.1.1.1,v.2.1.1.1.1,v.2.1.2,v.1.1.2),v.1.2)

def install (k : ℕ) (g : Bins.Gate E) (v : Spec E × Tape) : Run Register :=
  let r := compile k g (installation v)
  (((v.2.1.1,v.2.1.2,r.1),v.2.2),r.2)

theorem moveClose : Move Bit close := by
  unfold close retain
  certify_cost

theorem checkedInstall (k : ℕ) (g : Bins.Gate E) :
    Checked Bit (fun v => keep v.1 (install k g v)) := by
  have pre : Move Bit (fun v : Spec E × Tape => ((v.2.1.1,v.2.2),installation v)) := by
    unfold installation
    certify_cost
  have post : Move Bit (fun v : (Table × Words) × Batch E × Directory =>
      (((v.2.1.1.1,v.2.1.1.2.2.2),v.2.1.2),
        (v.1.1,v.2.1.1.2.2.1,v.2.2),v.1.2)) := by certify_cost
  exact .output (.input pre (.frame (checkedCompile k g))) post

theorem close_install (k : ℕ) (g : Bins.Gate E) (v : Spec E × Tape) :
    close (install k g v).1 = v.2 := rfl

variable {v : Shelf} {d : Shape} {x : Kit} {S : Bins.Snapshot E} {w : Register}
    {cols : Short.Columns} {C F : ℕ}

def Present (d : Shape) (x : Kit) (v : Shelf) := retain v = x ∧ v.1.1.1 = d

theorem Present.stable (ok : Present d x v) (valid : (side S v cols C F).valid w) :
    Stable d x S (close w) := by
  rw [← ok.1,← ok.2]
  exact ⟨congrArg retain valid.1,valid.2⟩

theorem Present.charge (ok : Present d x v) :
    (side S v cols C F).bank w = Tiny.charge d x C (close w) := by
  rw [← ok.1,← ok.2]
  rfl

end GMP.Near.Tiny
