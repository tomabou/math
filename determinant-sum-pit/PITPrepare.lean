import PITPack

/-!
# Certified starting points, mixtures and centers

All input-independent cost expressions below serve as budgets of actual
Code programs. Heights are proof parameters, not branching conditions.
-/

noncomputable section
set_option autoImplicit false
namespace BoundedRank.PIT
open Algorithm

variable {s d m n g : ℕ} {F : Type} [Field F] [Height F]

abbrev Samples (s n : ℕ) (F : Type) := Fin s → Point n F
abbrev Query (s m n g : ℕ) (F : Type) := Batch s m n F × (Fin g → F)
abbrev At (s m n g : ℕ) (F : Type) := Query s m n g F × Point n F

def QueryBound (H G : ℕ) (q : Query s m n g F) := BatchBound H q.1 ∧ VBound G q.2
def AtBound (H G X : ℕ) (u : At s m n g F) := QueryBound H G u.1 ∧ VBound X u.2

def baseCost (t : Config s d) (m n g H G : ℕ) :=
  1+(3+stackCost d m m n H+1)+1+iterateCost t.single t.first m m n g H G+1

def startsCost (t : Config s d) (m n g H G : ℕ) :=
  (s+1)*(11+baseCost t m n g H G+1+1+2)

def mixCost (s n X G : ℕ) :=
  let elem := 18+G+X+1
  let entry := (s+1)*(elem+1+(G+X)+3)
  (n+1)*(entry+1+2)

def mixHeight (t : Config s d) (m n G : ℕ) := s*(G + reach t.single n G m + 1)

def coresCost (s d m n H X : ℕ) :=
  let st := 8+stackCost d m m n H+1
  let ev := 11+evalCost m m n H X+1
  let pr := projectCost d m m n (LA.factorHeight m m H) (evalHeight n H X)
  (s+1)*(st+ev+1+pr+1+1+1+2)

def centerCost (t : Config s d) (m n g H G X : ℕ) :=
  let T := arrayHeight m m n H X
  let D := 6+coresCost s d m n H X+1+joinCost s d n T+1
  let z := D+3+1+WS.saturateCost t.combined t.last n g T G+1
  2+z+1+WS.pointAddCost n X (shiftSize t.combined n G)+1

def destHeight (t : Config s d) (n G X : ℕ) := X+shiftSize t.combined n G+1

def certBase (t : Config s d) (H G : ℕ) :
    Cert F (fun q : Instance m m n g F => InRange H G q)
      (fun q => basePoint t q.1 q.2) (baseCost t m n g H G) := by
  let q := Cert.id (F := F) (P := fun q : Instance m m n g F => InRange H G q)
  let prep := q.pair (q.fst.snd.thenDo (certStack d H) (fun _ h => h.1.2))
  exact prep.thenDo (certIterate t.single t.first H G) (fun _ h => ⟨h,stack_bound h.1⟩)

def certStarts (t : Config s d) (H G : ℕ) :
    Cert F (fun q : Query s m n g F => QueryBound H G q)
      (fun q => starts t q.1 q.2) (startsCost t m n g H G) := by
  let P (q : Query s m n g F) := QueryBound H G q
  let x := Cert.id (F := F) (P := fun u : Query s m n g F × Fin s => P u.1)
  let inp := (x.fst.fst.read x.snd).snd.pair x.fst.snd
  let a := inp.thenDo (certBase t H G) (fun u h => ⟨(h.1 u.2).2,h.2⟩)
  exact (Cert.tab (P := P) (f := fun q => starts t q.1 q.2) a).weaken
    (by rw [Fintype.card_fin]; exact le_rfl)

theorem startsBound (t : Config s d) {p : Batch s m n F} {a : Fin g → F} {G : ℕ}
    (h : VBound G a) (j : Fin s) : VBound (reach t.single n G m) (starts t p a j) :=
  iterate_bound t.single t.first (q := assemble d (p j).2 a) h m

theorem ht_mix {X G : ℕ} {a : Samples s n F} {u : Point s F}
    (ha : ∀ j, VBound X (a j)) (hu : VBound G u) : VBound (s*(G+X+1)) (mix a u) := by
  intro i
  simpa only [Fintype.card_fin] using
    ht_sum (a := fun j => u j * a j i)
      (fun j => (ht_mul _ _).trans (Nat.add_le_add (hu j) (ha j i)))

def certMix (X G : ℕ) :
    Cert F (fun p : Samples s n F × Point s F => (∀ j, VBound X (p.1 j)) ∧ VBound G p.2)
      (fun p => mix p.1 p.2) (mixCost s n X G) := by
  let P (p : Samples s n F × Point s F) := (∀ j, VBound X (p.1 j)) ∧ VBound G p.2
  let Q (q : (Samples s n F × Point s F) × Fin n) := P q.1
  let term (q : (Samples s n F × Point s F) × Fin n) (j : Fin s) := q.1.2 j * q.1.1 j q.2
  let x := Cert.id (F := F) (P := fun w : ((Samples s n F × Point s F) × Fin n) × Fin s => Q w.1)
  let l := x.fst.fst.snd.read x.snd
  let r := (x.fst.fst.fst.read x.snd).read x.fst.snd
  let prod := l.mul r (fun _ h => h.2 _) (fun _ h => h.1 _ _)
  let entry := Cert.sum (P := Q) (f := term) prod
    (fun q h j => (ht_mul _ _).trans (Nat.add_le_add (h.2 j) (h.1 j q.2)))
  exact (Cert.tab (P := P) (f := fun q => mix q.1 q.2) entry).weaken (by
    rw [Fintype.card_fin,Fintype.card_fin]
    exact le_rfl)

theorem ht_cores (d : ℕ) {p : Batch s m n F} {x : Point n F} {H X : ℕ}
    (h : BatchBound H p) (hx : VBound X x) :
    CoreBound (arrayHeight m m n H X) (cores d p x) :=
  fun j => project_bound (stack_bound (h j).2) (eval_bound (h j).2 hx)

def certCores (d H X : ℕ) :
    Cert F (fun q : Batch s m n F × Point n F => BatchBound H q.1 ∧ VBound X q.2)
      (fun q => cores d q.1 q.2) (coresCost s d m n H X) := by
  let P (q : Batch s m n F × Point n F) := BatchBound H q.1 ∧ VBound X q.2
  let x := Cert.id (F := F) (P := fun u : (Batch s m n F × Point n F) × Fin s => P u.1)
  let p := (x.fst.fst.read x.snd).snd
  let st := p.snd.thenDo (certStack d H) (fun u h => (h.1 u.2).2.2)
  let ev := (p.pair x.fst.snd).thenDo (certEval H X) (fun u h => ⟨(h.1 u.2).2,h.2⟩)
  let proj := (st.pair ev).thenDo
    (certProject (LA.factorHeight m m H) (evalHeight n H X))
    (fun u h => ⟨stack_bound (h.1 u.2).2,eval_bound (h.1 u.2).2 h.2⟩)
  exact (Cert.tab (P := P) (f := fun q => cores d q.1 q.2) proj.snd).weaken
    (by rw [Fintype.card_fin]; exact le_rfl)

theorem ht_center (t : Config s d) {p : Batch s m n F} {a : Fin g → F} {x : Point n F}
    {G X : ℕ} (ha : VBound G a) (hx : VBound X x) :
    VBound (destHeight t n G X) (center t p a x) :=
  add_bound hx (WS.saturate_height t.combined t.last _ ha)

def certCenter (t : Config s d) (H G X : ℕ) :
    Cert F (fun q : At s m n g F => AtBound H G X q)
      (fun q => center t q.1.1 q.1.2 q.2) (centerCost t m n g H G X) := by
  let T := arrayHeight m m n H X
  let x := Cert.id (F := F) (P := fun q : At s m n g F => AtBound H G X q)
  let ds := (x.fst.fst.pair x.snd).thenDo (certCores d H X) (fun _ h => ⟨h.1.1,h.2⟩)
  let D := ds.thenDo (certJoint T) (fun _ h => ht_cores d h.1.1 h.2)
  let z := (D.pair x.fst.snd).thenDo (WS.certSaturate t.combined t.last T G)
    (fun _ h => ⟨ht_joint (ht_cores d h.1.1 h.2),h.1.2⟩)
  exact (x.snd.pair z).thenDo (WS.certPointAdd X (shiftSize t.combined n G))
    (fun _ h => ⟨h.2,WS.saturate_height t.combined t.last _ h.1.2⟩)

end BoundedRank.PIT
