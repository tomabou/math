import FastLDMI.Audit.Sites.Zone
import FastLDMI.Audit.Sites.StampedCheck
import FastLDMI.Audit.Sites.Direct

/-!
The edge test, normalization test and ambient detector are independent
of cells outside the normal's stored coordinates. In the detector the
point lookup may speculatively read an untouched slot, but the final
branch and the total charge are independent of its contents.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

variable {X : Label V K} {l : List V} {g : V → K} [DecidableEq K]

theorem quiet_local (a : AgreeRows l X.normal g) (r : V → K) :
    Route.quietScan X.site r l = Route.quietScan (X.withRow g).site r l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨v,b⟩ := List.forall_mem_cons.mp a
    rw [Route.quietScan,Route.quietScan,ih b]
    simp only [Label.site,Label.withRow,v]

theorem inner_local (a : AgreeRows l X.normal g) (B : Matrix V V K) (j : V) :
    Audit.Scan.inner B X.site j l = Audit.Scan.inner B (X.withRow g).site j l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨v,b⟩ := List.forall_mem_cons.mp a
    rw [Audit.Scan.inner,Audit.Scan.inner,ih b]
    simp only [Label.site,Label.withRow,v]

def Card.withRow (A : Card V K) (g : V → K) : Card V K := ⟨A.keys,A.pivot,g⟩
variable {A : Card V K}

theorem probe_local (a : AgreeRows A.keys.rows A.normal g) (B : Matrix V V K) (j : V) :
    probe B A j = probe B (A.withRow g) j := by
  dsimp only [probe]
  rw [inner_local (X:=A.label) a]
  rfl

theorem sweep_local (a : AgreeRows A.keys.rows A.normal g) (B : Matrix V V K) (l : List V) :
    sweep B A l = sweep B (A.withRow g) l := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [sweep,sweep,probe_local a,ih]

theorem normalized_local (a : AgreeRows A.keys.rows A.normal g) (B : Matrix V V K)
    (l : List V) (D : Finset V) :
    let y := normalizeCard B l D A
    let z := normalizeCard B l D (A.withRow g)
    y.time = z.time ∧ y.result.keys = z.result.keys ∧ y.result.pivot = z.result.pivot ∧
      AgreeRows y.result.keys.rows y.result.normal z.result.normal := by
  dsimp only [normalizeCard]
  rw [sweep_local a]
  split
  · exact ⟨rfl,rfl,rfl,a⟩
  exact ⟨rfl,rfl,rfl,fun _ _ => rfl⟩

open Pulse

theorem detect_local (v : Direct A.keys) (p : AgreeRows A.keys.rows A.normal g)
    (D : Finset V) (u : V → V) (label : V → Option ℕ) (a : ℕ) (i : V) :
    detect D u A label a i = detect D u (A.withRow g) label a i := by
  by_cases w : i ∈ A.keys.rows
  · apply pulse_eq <;>
      simp only [detect,Card.withRow,bind_val,bind_time,ref_val,ref_time,
        Pulse.read,p i w]
  apply pulse_eq <;>
    simp only [detect,Card.withRow,bind_val,bind_time,ref_val,ref_time,
      directBit_exact v,Pulse.read,Pulse.bit,test_val,
      test_time,decide_eq_true_eq,List.mem_toFinset,w,↓reduceIte]
  rfl

end FastLDMI.Audit.Sites
