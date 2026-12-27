import WSJourney
import WSCertGrid
import WSCertScore
import ModelProbe

/-!
# Costed saturation, with recomputation from the original array

Each iteration checks the entire sparse test family in a fixed order and
adds the first successful displacement. The only dynamic state is the sum
of the selected displacements. Its height grows by at most G+1 per step,
where G bounds a grid entry.
-/

set_option autoImplicit false
noncomputable section

namespace BoundedRank.WS
variable {F X : Type} [Field F] [Height F] {d n g : ℕ}

def pointAddCost (n U V : ℕ) := (n+1)*(12+U+V+4)

def certPointAdd (U V : ℕ) :
    Cert F (fun p : Point n F × Point n F =>
      (∀ i, ht (p.1 i) ≤ U) ∧ ∀ i, ht (p.2 i) ≤ V)
      (fun p => p.1+p.2) (pointAddCost n U V) := by
  let P (p : Point n F × Point n F) :=
    (∀ i, ht (p.1 i) ≤ U) ∧ ∀ i, ht (p.2 i) ≤ V
  let r := Cert.id (F := F) (P := fun q : (Point n F × Point n F) × Fin n => P q.1)
  let body := (r.fst.fst.read r.snd).add (r.fst.snd.read r.snd)
    (fun q h => h.1 q.2) (fun q h => h.2 q.2)
  exact (Cert.tab (P := P) (f := fun q => q.1+q.2) body).weaken
    (by rw [Fintype.card_fin]; exact le_rfl)

/-- The failure flag is examined before any observation is evaluated. -/
def atCost (s : Budget d) (n H Z : ℕ) :=
  probeCost d n H Z + 1 + (2+scoreCost s n (probeHeight d n H Z)+1+1) + 1

def certAt (s : Budget d) (H Z : ℕ) :
    Cert F (fun q : Data d n F × Point n F =>
      (∀ i, ht (q.1 i) ≤ H) ∧ ∀ j, ht (q.2 j) ≤ Z)
      (fun q => (probe q.1 q.2).map (score s)) (atCost s n H Z) := by
  let P (q : Data d n F × Point n F) :=
    (∀ i, ht (q.1 i) ≤ H) ∧ ∀ j, ht (q.2 j) ≤ Z
  let Q (q : (Data d n F × Point n F) × Data d n F) :=
    P q.1 ∧ probe q.1.1 q.1.2 = some q.2
  let r := Cert.id (F := F) (P := Q)
  let yes := (r.snd.thenDo (certScore s (probeHeight d n H Z))
    (fun _ h => ht_probe h.1.1 h.1.2 h.2)).some
  exact ((certProbe (H := H) (G := Z)).optCase Cert.none yes).congr
    (by intro q _; cases probe q.1 q.2 <;> rfl)

private def less (i j : Option ℕ) : Bool :=
  match i,j with
  | some a,some b => decide (a < b)
  | _,_ => false

private def certLess :
    Cert F (fun _ : Option ℕ × Option ℕ => True) (fun q => less q.1 q.2) 15 := by
  let P (_ : Option ℕ × Option ℕ) := True
  let Q (q : (Option ℕ × Option ℕ) × ℕ) := P q.1 ∧ q.1.1 = some q.2
  let R (q : ((Option ℕ × Option ℕ) × ℕ) × ℕ) := Q q.1 ∧ q.1.1.2 = some q.2
  let r := Cert.id (F := F) (P := R)
  let cmp := r.fst.snd.lt r.snd
  let cmp' := (Cert.id (F := F) (P := Q)).fst.snd.optCase (Cert.bool false) cmp
  exact ((Cert.id (F := F) (P := P)).fst.optCase (Cert.bool false) cmp').congr
    (by rintro ⟨a,b⟩ _; cases a <;> cases b <;> rfl)

def improveCost (s : Budget d) (n H Z G : ℕ) :=
  atCost s n H Z + pointAddCost n Z G + atCost s n H (Z+G+1) + 40

def certImproving (s : Budget d) (H Z G : ℕ) :
    Cert F (fun q : (Data d n F × Point n F) × Point n F =>
      (∀ i, ht (q.1.1 i) ≤ H) ∧ (∀ j, ht (q.1.2 j) ≤ Z) ∧ ∀ j, ht (q.2 j) ≤ G)
      (fun q => improving s q.1.1 q.1.2 q.2) (improveCost s n H Z G) := by
  let P (q : (Data d n F × Point n F) × Point n F) :=
    (∀ i, ht (q.1.1 i) ≤ H) ∧ (∀ j, ht (q.1.2 j) ≤ Z) ∧ ∀ j, ht (q.2 j) ≤ G
  let r := Cert.id (P := P) (F := F)
  let old := r.fst.thenDo (certAt s H Z) (fun _ h => ⟨h.1,h.2.1⟩)
  let moved := (r.fst.snd.pair r.snd).thenDo (certPointAdd Z G) (fun _ h => h.2)
  let new := (r.fst.fst.pair moved).thenDo (certAt s H (Z+G+1)) (by
    intro q h
    exact ⟨h.1, fun i => (ht_add (q.1.2 i) (q.2 i)).trans
      (Nat.succ_le_succ (Nat.add_le_add (h.2.1 i) (h.2.2 i)))⟩)
  let cmp := (old.pair new).thenDo certLess (fun _ _ => trivial)
  exact (cmp.weaken (by unfold improveCost; omega)).congr (by
    intro q _
    unfold improving
    cases probe q.1.1 q.1.2 <;> cases probe q.1.1 (q.1.2+q.2) <;> rfl)

def climbCost (s : Budget d) (L n g H Z G : ℕ) :=
  findCost L n g 3 (11+improveCost s n H Z G+1) + 2 + (6+pointAddCost n Z G+1) + 1

abbrev Input (d n g : ℕ) (F : Type) := Data d n F × (Fin g → F)

def valid (H G : ℕ) (x : Input d n g F) :=
  (∀ i, ht (x.1 i) ≤ H) ∧ ∀ j, ht (x.2 j) ≤ G

def certClimb (s : Budget d) (L H Z G : ℕ) :
    Cert F (fun q : Input d n g F × Point n F =>
      valid H G q.1 ∧ ∀ i, ht (q.2 i) ≤ Z)
      (fun q => climb s L q.1.2 q.1.1 q.2) (climbCost s L n g H Z G) := by
  let P (q : Input d n g F × Point n F) := valid H G q.1 ∧ ∀ i, ht (q.2 i) ≤ Z
  let test (q : Input d n g F × Point n F) := improving s q.1.1 q.2
  let Q (q : (Input d n g F × Point n F) × Point n F) :=
    P q.1 ∧ ∀ i, ht (q.2 i) ≤ G
  let r := Cert.id (P := Q) (F := F)
  let pack := (r.fst.fst.fst.pair r.fst.snd).pair r.snd
  let trial := pack.thenDo (certImproving s H Z G) (fun _ h => ⟨h.1.1.1,h.1.2,h.2⟩)
  let x := Cert.id (P := P) (F := F)
  let first := certFindSmall (p := test) L x.fst.snd (fun _ h => h.1.2) trial
  let R (q : (Input d n g F × Point n F) × Point n F) :=
    P q.1 ∧ findSmall L q.1.1.2 (test q.1) = some q.2
  let y := Cert.id (P := R) (F := F)
  let yes := (y.fst.snd.pair y.snd).thenDo (certPointAdd Z G)
    (fun _ h => ⟨h.1.2,small_height h.1.1.2 (findSmall_some h.2).1⟩)
  exact (first.optCase (x.snd.restrict (fun _ h => h.1)) yes).congr
    (by intro q _; unfold climb; dsimp only [test]
        cases findSmall L q.1.2 (improving s q.1.1 q.2) <;> rfl)

def saturateCost (s : Budget d) (L n g H G : ℕ) :=
  zeroCost n + (count s n + 1) * (climbCost s L n g H (count s n * (G+1)) G + 2)

/-- The same costed code computes the point in `saturate_ok`. -/
def certSaturate (s : Budget d) (L H G : ℕ) :
    Cert F (fun q : Data d n F × (Fin g → F) =>
      (∀ e, ht (q.1 e) ≤ H) ∧ ∀ j, ht (q.2 j) ≤ G)
      (fun q => saturate s L q.2 q.1) (saturateCost s L n g H G) := by
  let I (i : ℕ) (_ : Input d n g F) (z : Point n F) := ∀ j, ht (z j) ≤ i*(G+1)
  let step (q : Input d n g F) := climb s L q.2 q.1
  let body := certClimb (F := F) (n := n) (g := g) s L H (count s n * (G+1)) G
  refine Cert.loop (P := valid H G) (step := step) (count s n) I (certZero n)
    (by intro x _ i; simp) (body.restrict ?_) ?_
  · rintro q ⟨h,i,lt,hi⟩
    exact ⟨h,fun j => (hi j).trans (Nat.mul_le_mul_right _ lt.le)⟩
  · intro i _ q h z hz j
    dsimp only [step]
    rw [Nat.succ_mul]
    exact climb_height s L q.1 h.2 hz j

section Polynomial
variable {size N W A B C : X → ℕ}

theorem pbound_pointAddCost (hn : PBound size N) (ha : PBound size A) (hb : PBound size B) :
    PBound size (fun u => pointAddCost (N u) (A u) (B u)) :=
  (hn.add (.const 1)).mul ((((PBound.const 12).add ha).add hb).add (.const 4))

theorem pbound_atCost (s : Budget d) (hn : PBound size N)
    (ha : PBound size A) (hb : PBound size B) :
    PBound size (fun u => atCost s (N u) (A u) (B u)) := by
  have hp := pbound_probeCost (.const d) hn ha hb
  have hz := pbound_probeHeight (.const d) hn ha hb
  have hsc := pbound_scoreCost s hn hz
  exact ((hp.add (.const 1)).add
    ((((PBound.const 2).add hsc).add (.const 1)).add (.const 1))).add (.const 1)

theorem pbound_improveCost (s : Budget d) (hn : PBound size N)
    (ha : PBound size A) (hb : PBound size B) (hc : PBound size C) :
    PBound size (fun u => improveCost s (N u) (A u) (B u) (C u)) := by
  have old := pbound_atCost s hn ha hb
  have shift := pbound_pointAddCost hn hb hc
  have new := pbound_atCost s hn ha ((hb.add hc).add (.const 1))
  exact ((old.add shift).add new).add (.const 40)

theorem pbound_climbCost (s : Budget d) (L : ℕ) (hn : PBound size N) (hw : PBound size W)
    (ha : PBound size A) (hb : PBound size B) (hc : PBound size C) :
    PBound size (fun u => climbCost s L (N u) (W u) (A u) (B u) (C u)) := by
  have ht := pbound_improveCost s hn ha hb hc
  have hp := pbound_findCost L hn hw (.const 3) (((PBound.const 11).add ht).add (.const 1))
  have shift := pbound_pointAddCost hn hb hc
  exact ((hp.add (.const 2)).add (((PBound.const 6).add shift).add (.const 1))).add (.const 1)

theorem pbound_count (s : Budget d) (hn : PBound size N) :
    PBound size (fun u => count s (N u)) :=
  (PBound.const s.2.card).mul ((hn.add (.const 1)).pow (s.2.sup Test.arity))

theorem pbound_saturateCost (s : Budget d) (L : ℕ) (hn : PBound size N) (hw : PBound size W)
    (ha : PBound size A) (hc : PBound size C) :
    PBound size (fun u => saturateCost s L (N u) (W u) (A u) (C u)) := by
  have hm := pbound_count s hn
  have body := pbound_climbCost s L hn hw ha (hm.mul (hc.add (.const 1))) hc
  exact (pbound_zeroCost hn).add ((hm.add (.const 1)).mul (body.add (.const 2)))

end Polynomial
end BoundedRank.WS
