import PfaffianRecognition.Polynomial
import AlgorithmField
import ModelEnum

/-!
# Lowering to a closed program over the base field

The program constructs its grid and implements arithmetic over K(t) with
coefficient buffers over K. At the end we take K to be the two-element
field. Input addresses, output bits and branches are unchanged by lowering.
-/
noncomputable section
set_option autoImplicit false
namespace Pfaffian.Cost
open BoundedRank BoundedRank.Algorithm BoundedRank.Scalar BoundedRank.Carrier
open scoped Classical

variable {K : Type} [Field K] {n m g H : ℕ} {t : Plan}

def prepare (K : Type) [Field K] (g H : ℕ) (G : Graph n m) : Query n m g (Fraction K H) :=
  (G,fun i => opPower K H i.val)

def prepareCost (g H : ℕ) := 1+(g+1)*(3+simCost H+1+1+2)+1

def certPrepare (K : Type) [Field K] (n m g H : ℕ) :
    Total K (fun G : Graph n m => prepare K g H G) (prepareCost g H) := by
  letI := trivialHeight K
  let z := Total.arg K (Graph n m)
  let w := Total.arg K (Graph n m × Fin g)
  let power := Total.feed w.snd.val (certPower K H)
  let grid := Cert.tab (P := fun _ => True)
    (f := fun _ : Graph n m => fun i : Fin g => opPower K H i.val) power
  exact (z.pair grid).weaken (by
    simp only [Fintype.card_fin,Index.width_fin,prepareCost]; exact le_rfl)

theorem prepare_ok (K : Type) [Field K] (G : Graph n m) (hg : g ≤ H) :
    letI := trivialHeight K
    ((native (certPrepare K n m g H)).run G).Good
      (rel (F := Aux K) (R := Fraction K H) (X := Query n m g (Aux K))
        (Rep (K := K) (H := H)) (G,powers K g)) (prepareCost g H) (prepareCost g H) := by
  letI := trivialHeight K
  refine native_good (certPrepare K n m g H) (x := G) (fun _ => ⟨rfl,rfl⟩) ?_
  intro v e
  exact ⟨e.1,fun i => frac_eq (e.2 i) ▸ rep_power K (i.isLt.le.trans hg)⟩

def capacity (t : Plan) (n m g : ℕ) := answerCost t n m g g + g

def programCost (t : Plan) (n m : ℕ) :=
  let g := width t m
  let b := answerCost t n m g g
  prepareCost g (b+g) + b*simCost (b+g)

/-- Every program has only base-field scalar instructions. -/
def program (t : Plan) (K : Type) [Field K] (n m : ℕ) :
    Code K (Graph n m) (Option (Direction m)) := by
  letI := trivialHeight K
  let g := width t m
  let H := capacity t n m g
  let a := native (certPrepare K n m g H)
  let b := (certAnswer (F := Aux K) (n := n) (m := m) (g := g) t g).lower (backend K H)
  exact .seq a b.code

omit [Field K] in
private lemma option_eq {R : Type} {r : K → R → Prop} {u v : Option (Direction m)}
    (h : rel (F := K) (X := Option (Direction m)) r u v) : u = v := by
  cases u <;> cases v
  · rfl
  · exact False.elim h
  · exact False.elim h
  · exact congrArg some (funext h)

private lemma seq_value {Y : Type} [Height K] (a : Code K (Graph n m) Y)
    (b : Code K Y (Option (Direction m))) (G : Graph n m)
    {v : Option (Direction m)} (h : v = (b.run (a.run G).value).value) :
    ((a.seq b).run G).value = v := by
  rw [Code.run]
  exact h.symm

theorem program_value (t : Plan) (K : Type) [Field K] (G : Graph n m) :
    (runField (program t K n m) G).value = answer t G (powers K (width t m)) := by
  letI := trivialHeight K
  let g := width t m
  let H := capacity t n m g
  let a := native (certPrepare K n m g H)
  let b := (certAnswer (F := Aux K) (n := n) (m := m) (g := g) t g).lower (backend K H)
  have prep := prepare_ok K G (show g ≤ H from Nat.le_add_left _ _)
  have h := b.spec (show answerCost t n m g g ≤ H from Nat.le_add_right _ _)
    (G,powers K g) (powers_bound K g) (a.run G).value prep.ok
  exact seq_value a b.code G (option_eq h.ok)

theorem program_correct [CharP K 2] (cfg : t.Sound) (G : Graph n m) :
    Spec G (runField (program t K n m) G).value := by
  letI := infiniteAux K
  letI : CharP (Aux K) 2 := ⟨fun i => by
    rw [← CharP.cast_eq_zero_iff K 2 i,← map_natCast (constants K) i,
      map_eq_zero_iff _ (constants K).injective]⟩
  rw [program_value]
  exact answer_correct cfg G (powers_injective K _)

theorem program_work (t : Plan) (K : Type) [Field K] (n m : ℕ) :
    (program t K n m).work ≤ programCost t n m := by
  letI := trivialHeight K
  let g := width t m
  let H := capacity t n m g
  let a := (certPrepare K n m g H).lower (direct K (prepareCost g H))
  let b := (certAnswer (F := Aux K) (n := n) (m := m) (g := g) t g).lower (backend K H)
  exact Nat.add_le_add (a.work_le.trans_eq (Nat.mul_one _)) b.work_le

/-- The additional n accounts for the input vertex names. -/
theorem program_indices (t : Plan) (K : Type) [Field K] (G : Graph n m) :
    letI := trivialHeight K
    (program t K n m).indexPeak G ≤ n + (runField (program t K n m) G).steps := by
  letI := trivialHeight K
  let g := width t m
  let H := capacity t n m g
  let a := (certPrepare K n m g H).lower (direct K (prepareCost g H))
  let b := (certAnswer (F := Aux K) (n := n) (m := m) (g := g) t g).lower (backend K H)
  have sz (i : Fin n) : i.val.size ≤ n := (Layout.size_le_self _).trans i.isLt.le
  exact (a.safe.seq b.safe G n fun i => ⟨sz (G i).1,sz (G i).2⟩).1

variable {U : Type} {s M N : U → ℕ}

theorem poly_program (t : Plan) (n : PBound s N) (m : PBound s M) :
    PBound s (fun x => programCost t (N x) (M x)) := by
  let c := PBound.const (s := s)
  have g := poly_width t m
  have b := poly_answer t n m g g
  have w := simCost_poly (b.add g)
  have grid := (g.add (c 1)).mul (((((c 3).add w).add (c 1)).add (c 1)).add (c 2))
  exact (((c 1).add grid).add (c 1)).add (b.mul w)

end Pfaffian.Cost
