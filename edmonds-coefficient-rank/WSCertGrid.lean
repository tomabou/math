import WSGrid
import Model
import ModelPoly

/-!
# Cost of sparse trials

A command makes one vector by testing the row index at each entry. A scan
at the next level uses this operation to extend the leaf continuation.
Both the continuation and the grid accessor are programs in the same model.
-/

set_option autoImplicit false
noncomputable section

namespace BoundedRank.WS
variable {F X Y : Type} [Field F] [Height F] {n g H a b : ℕ} {P : X → Prop}

def zeroCost (n : ℕ) := (n+1)*4

def certZero [Carrier F X] (n : ℕ) : Cert F P (fun _ => (0 : Point n F)) (zeroCost n) := by
  exact (Cert.tab (F := F) (P := P) (f := fun (_ : X) (_ : Fin n) => (0 : F)) Cert.zero).weaken
    (by rw [Fintype.card_fin]; exact le_rfl)

private abbrev OverInput (n g : ℕ) (F : Type) :=
  ((Fin g → F) × Cmd n g) × Point n F

private def certUpdate (Q : OverInput n g F × (Fin n × Fin g) → Prop) :
    Cert F Q (fun p => Function.update p.1.2 p.2.1 (p.1.1.1 p.2.2)) ((n+1)*29) := by
  let f (p : OverInput n g F × (Fin n × Fin g)) : Point n F :=
    Function.update p.1.2 p.2.1 (p.1.1.1 p.2.2)
  have body : Cert F (fun p : (OverInput n g F × (Fin n × Fin g)) × Fin n => Q p.1)
      (fun p => f p.1 p.2) 26 := by
    let r := Cert.id (F := F)
      (P := fun p : (OverInput n g F × (Fin n × Fin g)) × Fin n => Q p.1)
    let yes := r.fst.fst.fst.fst.read r.fst.snd.snd
    let no := r.fst.fst.snd.read r.snd
    exact ((r.snd.eqI r.fst.snd.fst).branch
      (yes.restrict (fun _ h => h.1)) (no.restrict (fun _ h => h.1))).congr
      (by intro p _; simp [f,Function.update_apply])
  exact (Cert.tab (P := Q) (f := f) body).weaken (by rw [Fintype.card_fin]; exact le_rfl)

def overwriteCost (n : ℕ) := 5 + (n+1)*29 + 1

private def certOverwrite :
    Cert F (fun _ : OverInput n g F => True)
      (fun p => overwrite p.1.1 p.1.2 p.2) (overwriteCost n) := by
  let r := Cert.id (F := F) (P := fun _ : OverInput n g F => True)
  exact (r.fst.snd.optCase (r.snd.restrict fun _ h => h.1) (certUpdate _)).congr
    (by rintro ⟨⟨x,c⟩,y⟩ _; cases c <;> rfl)

lemma overwrite_height {x : Fin g → F} {y : Point n F} (c : Cmd n g)
    (hx : ∀ j, ht (x j) ≤ H) (hy : ∀ i, ht (y i) ≤ H) (i : Fin n) :
    ht (overwrite x c y i) ≤ H := by
  rcases c with _|⟨j,k⟩
  · exact hy i
  · rw [overwrite,Function.update_apply]
    split
    · exact hx k
    · exact hy i

/-- The two final arguments account for the grid program and the leaf program. -/
def walkCost (n g : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, b => 1 + zeroCost n + 1 + b + 1
  | L+1, a, b =>
    (n*g+2) * (walkCost n g L (2+a+1) (a+b+overwriteCost n+32) + 6)

def findCost (L n g a b : ℕ) :=
  match L with
  | 0 => 1
  | k+1 => walkCost n g k a (b+5)

def certWalk [Carrier F X] [Carrier F Y] {x : X → Fin g → F} {p : X → Point n F → Option Y}
    (L : ℕ) (hx : Cert F P x a) (bound : ∀ v, P v → ∀ j, ht (x v j) ≤ H)
    (hp : Cert F (fun q : X × Point n F => P q.1 ∧ ∀ i, ht (q.2 i) ≤ H)
      (fun q => p q.1 q.2) b) :
    Cert F P (fun v => walk (x v) L (p v)) (walkCost n g L a b) := by
  induction L generalizing X a b with
  | zero =>
    let r := Cert.id (F := F) (P := P)
    exact (r.pair (certZero n)).thenDo hp (fun _ h => ⟨h,by simp⟩)
  | succ L ih =>
    let Q (q : X × Cmd n g) := P q.1
    let R (q : (X × Cmd n g) × Point n F) := Q q.1 ∧ ∀ i, ht (q.2 i) ≤ H
    let r := Cert.id (F := F) (P := R)
    let pack := ((r.fst.fst.thenDo hx (fun _ h => h.1)).pair r.fst.snd).pair r.snd
    let changed := pack.thenDo certOverwrite (fun _ _ => trivial)
    let leaf (q : X × Cmd n g) (y : Point n F) := p q.1 (overwrite (x q.1) q.2 y)
    have trial : Cert F R (fun q => leaf q.1 q.2) (a+b+overwriteCost n+32) :=
      ((r.fst.fst.pair changed).thenDo hp
        (fun q h => ⟨h.1,overwrite_height q.1.2 (bound _ h.1) h.2⟩)).weaken (by omega)
    let hx' := (Cert.id (F := F) (P := Q)).fst.thenDo hx (fun _ h => h)
    let next := ih (p := leaf) hx' (fun q h => bound q.1 h) trial
    let each (v : X) (c : Cmd n g) := walk (x v) L (leaf (v,c))
    exact (Cert.scan (P := P) (f := each) next).weaken (by
      simp only [Cmd,Fintype.card_option,Fintype.card_prod,Fintype.card_fin]
      exact le_rfl)

/-- Costed sparse search. The predicate receives the point explicitly,
so its certificate must pay for every use of this extra argument. -/
def certFindSmall [Carrier F X] {x : X → Fin g → F} {p : X → Point n F → Bool}
    (L : ℕ) (hx : Cert F P x a) (bound : ∀ v, P v → ∀ j, ht (x v j) ≤ H)
    (hp : Cert F (fun q : X × Point n F => P q.1 ∧ ∀ i, ht (q.2 i) ≤ H)
      (fun q => p q.1 q.2) b) :
    Cert F P (fun v => findSmall L (x v) (p v)) (findCost L n g a b) := by
  cases L with
  | zero => exact Cert.none
  | succ L =>
    let Q (q : X × Point n F) := P q.1 ∧ ∀ i, ht (q.2 i) ≤ H
    let yes := (Cert.id (F := F) (P := Q)).snd.some
    let leaf (v : X) (y : Point n F) := if p v y then some y else none
    exact certWalk (p := leaf) (b := b+5) L hx bound
      (hp.branch (yes.restrict (fun _ h => h.1)) Cert.none)

section Polynomial
variable {s N G A B : X → ℕ}

theorem pbound_zeroCost (hn : PBound s N) : PBound s (fun u => zeroCost (N u)) :=
  (hn.add (.const 1)).mul (.const 4)

theorem pbound_overwriteCost (hn : PBound s N) : PBound s (fun u => overwriteCost (N u)) :=
  ((PBound.const 5).add ((hn.add (.const 1)).mul (.const 29))).add (.const 1)

theorem pbound_walkCost (L : ℕ) (hn : PBound s N) (hg : PBound s G)
    (ha : PBound s A) (hb : PBound s B) :
    PBound s (fun u => walkCost (N u) (G u) L (A u) (B u)) := by
  induction L generalizing A B with
  | zero =>
    exact ((((PBound.const 1).add (pbound_zeroCost hn)).add (.const 1)).add hb).add (.const 1)
  | succ L ih =>
    have step := ih (((PBound.const 2).add ha).add (.const 1))
      (((ha.add hb).add (pbound_overwriteCost hn)).add (.const 32))
    exact ((hn.mul hg).add (.const 2)).mul (step.add (.const 6))

theorem pbound_findCost (L : ℕ) (hn : PBound s N) (hg : PBound s G)
    (ha : PBound s A) (hb : PBound s B) :
    PBound s (fun u => findCost L (N u) (G u) (A u) (B u)) := by
  cases L with
  | zero => exact .const 1
  | succ L => exact pbound_walkCost L hn hg ha (hb.add (.const 5))

end Polynomial
end BoundedRank.WS
