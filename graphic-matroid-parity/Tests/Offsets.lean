import GMP.Queries.Channels.Source

/-!
# Scalar power calls inside a comparison formula

Each formula is indexed by its actual row and point routines. The list
records the arguments to Chunk.scale, in order. A product takes a quotient
and a remainder. A sum follows only the branch selected by the ordinal.
This matters when the full ordinal is larger than the coordinate width.
-/

namespace GMP.Queries.OffsetChecks

open GMP.Cost Keys

variable {X Y V W : Type} {A B : Test X Y} {h i : ℕ}

inductive Plan : {X Y : Type} → Test X Y → Type 1 where
  | lt : Plan less
  | eq : Plan equal
  | swap {X Y : Type} {A : Test X Y} (u : Plan A) : Plan A.flip
  | view {X Y V W : Type} {A : Test X Y} (u : Plan A) (f : V → X) (g : W → Y) : Plan (A.reindex f g)
  | both {X Y : Type} {A B : Test X Y} (u : Plan A) (v : Plan B) : Plan (A.and B)
  | either {X Y : Type} {A B : Test X Y} (u : Plan A) (v : Plan B) : Plan (A.or B)

structure Invoice where
  places : List ℕ
  extra : ℕ

def Invoice.price (b : Invoice) :=
  b.extra + (b.places.map fun j => (Chunk.scale j).2).sum

def Invoice.plus (n : ℕ) (b : Invoice) : Invoice := ⟨b.places,b.extra+n⟩

def Invoice.join (n : ℕ) (b c : Invoice) : Invoice :=
  ⟨b.places ++ c.places,b.extra+c.extra+n⟩

def Plan.bill : {X Y : Type} → {T : Test X Y} → Plan T → ℕ → ℕ → Invoice
  | _,_,_,.lt,h,i => ⟨[h,i],12⟩
  | _,_,_,.eq,h,_ => ⟨[h],3⟩
  | _,_,_,.swap u,h,i => u.bill h i
  | _,_,_,.view u _ _,h,i => u.bill h i
  | _,_,_,.both (B := R) u v,h,i =>
    let n := R.count h
    Invoice.join (n.2+9) (u.bill h (i/n.1)) (v.bill h (i%n.1))
  | _,_,_,.either (A := L) u v,h,i =>
    let n := L.count h
    if i < n.1 then Invoice.plus (n.2+4) (u.bill h i)
    else Invoice.plus (n.2+6) (v.bill h (i-n.1))

theorem Plan.limit (u : Plan A) (ok : i < (A.count h).1) :
    ∀ j ∈ (u.bill h i).places, j ≤ h := by
  induction u generalizing i with
  | lt =>
    change i < h at ok
    simp [bill,ok.le]
  | eq => simp [bill]
  | swap _ ih => exact ih ok
  | view _ _ _ ih => exact ih ok
  | @both _ _ L R _ _ ih ig =>
    obtain ⟨f,g⟩ := split_bound (show i < (L.count h).1 * (R.count h).1 from ok)
    simp only [bill,Invoice.join,List.mem_append]
    exact fun j e => e.elim (ih f j) (ig g j)
  | @either _ _ L R _ _ ih ig =>
    change i < (L.count h).1 + (R.count h).1 at ok
    simp only [bill]
    split
    · exact ih (by assumption)
    · exact ig (by omega)

theorem Plan.pay (u : Plan A) (h i : ℕ) :
    (∀ x, (A.row ((h,i),x)).2 = (u.bill h i).price) ∧
    (∀ y, (A.point ((h,i),y)).2 = (u.bill h i).price) := by
  induction u generalizing i with
  | lt =>
    simp only [less,digit_eval,bill,Invoice.price,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,Chunk.scale_eq]
    constructor <;> intro <;> omega
  | eq =>
    simp only [equal,same_eval,bill,Invoice.price,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,Chunk.scale_eq]
    constructor <;> intro <;> omega
  | swap _ ih => exact (ih i).symm
  | view _ f g ih => exact ⟨fun x => (ih i).1 (f x),fun y => (ih i).2 (g y)⟩
  | @both _ _ L R _ _ ih ig =>
    obtain ⟨a,b⟩ := ih (i/(R.count h).1)
    obtain ⟨c,d⟩ := ig (i%(R.count h).1)
    simp only [Test.and,cross,Cost.bind,Cost.div,Cost.mod,conj,ret,bill,a,b,c,d,
      Invoice.price,Invoice.join,List.map_append,List.sum_append]
    constructor <;> intro <;> omega
  | @either _ _ L R _ _ ih ig =>
    by_cases e : i < (L.count h).1
    · obtain ⟨a,b⟩ := ih i
      simp only [Test.or,union_left _ _ _ e,bill,ite_eq_left e,a,b,Invoice.price,Invoice.plus]
      constructor <;> intro <;> omega
    · obtain ⟨a,b⟩ := ig (i-(L.count h).1)
      simp only [Test.or,union_right _ _ _ (Nat.le_of_not_lt e),bill,
        ite_eq_right e,a,b,Invoice.price,Invoice.plus]
      constructor <;> intro <;> omega

/-- Intermediate counts at all strict subformulas, including ones
used for branch offsets and quotient divisors. -/
def Plan.parts : {X Y : Type} → {T : Test X Y} → Plan T → ℕ → List ℕ
  | _,_,_,.lt,_ => []
  | _,_,_,.eq,_ => []
  | _,_,_,.swap u,h => u.parts h
  | _,_,_,.view u _ _,h => u.parts h
  | _,_,_,.both (A := L) (B := R) u v,h =>
    (L.count h).1 :: (R.count h).1 :: (u.parts h ++ v.parts h)
  | _,_,_,.either (A := L) (B := R) u v,h =>
    (L.count h).1 :: (R.count h).1 :: (u.parts h ++ v.parts h)

theorem Plan.counts (u : Plan A) (hp : 0 < h) :
    0 < (A.count h).1 ∧ ∀ j ∈ u.parts h, 0 < j ∧ j ≤ (A.count h).1 := by
  induction u with
  | lt => exact ⟨hp,by simp [parts]⟩
  | eq => exact ⟨Nat.zero_lt_one,by simp [parts]⟩
  | swap _ ih => exact ih
  | view _ _ _ ih => exact ih
  | @both _ _ L R _ _ ih ig =>
    have l := Nat.le_mul_of_pos_right (L.count h).1 ig.1
    have r := Nat.le_mul_of_pos_left (R.count h).1 ih.1
    refine ⟨Nat.mul_pos ih.1 ig.1,?_⟩
    intro j e
    simp only [parts,List.mem_cons,List.mem_append] at e
    rcases e with rfl|rfl|e|e
    · exact ⟨ih.1,l⟩
    · exact ⟨ig.1,r⟩
    · exact (ih.2 j e).imp_right fun t => t.trans l
    · exact (ig.2 j e).imp_right fun t => t.trans r
  | @either _ _ L R _ _ ih ig =>
    have l := Nat.le_add_right (L.count h).1 (R.count h).1
    have r := Nat.le_add_left (R.count h).1 (L.count h).1
    refine ⟨ih.1.trans_le l,?_⟩
    intro j e
    simp only [parts,List.mem_cons,List.mem_append] at e
    rcases e with rfl|rfl|e|e
    · exact ⟨ih.1,l⟩
    · exact ⟨ig.1,r⟩
    · exact (ih.2 j e).imp_right fun t => t.trans l
    · exact (ig.2 j e).imp_right fun t => t.trans r

structure Paired (D : Choice X Y) where
  nz : Plan D.nz
  zero : Plan D.zero

variable {D E : Choice X Y}

def Paired.pre (p : Paired D) (f : V → X) (g : W → Y) : Paired (D.pre f g) :=
  ⟨p.nz.view f g,p.zero.view f g⟩

def Paired.flip (p : Paired D) : Paired D.flip := ⟨p.nz.swap,p.zero.swap⟩

def Paired.sum (p : Paired D) (q : Paired E) : Paired (D.sum E) :=
  ⟨(p.nz.both q.zero).either (p.zero.both q.nz),
   (p.zero.both q.zero).either (p.nz.both q.nz)⟩

def Paired.duplicate (p : Paired D) : Paired D.duplicate :=
  (p.pre Prod.fst id).sum (p.pre Prod.snd id)

def Paired.repeated (p : Paired D) : (a : ℕ) → Paired (D.repeat a)
  | 0 => p
  | a+1 => (p.repeated a).duplicate

def Paired.walk : (a : ℕ) → {X : Type} → {D : Choice X Y} → Paired D → Paired (Choice.walk a D)
  | 0,_,_,p => p
  | a+1,_,_,p => walk a p.duplicate

def Paired.gate (p : Paired D) : Paired (Anchor.gate D) :=
  let i : Paired Anchor.matchId := ⟨.eq,.either .lt (.swap .lt)⟩
  let l := i.pre (@Prod.fst ℕ X) (@Prod.fst ℕ Y)
  let r := p.pre (@Prod.snd ℕ X) (@Prod.snd ℕ Y)
  ⟨l.nz.both r.nz,l.zero.either r.zero⟩

def compiled (R : Type) (a d b : ℕ) : Plan (Net.viewTest (Channels.walk R a d b)) :=
  let c : Paired smaller := ⟨.lt,.either (.swap .lt) .eq⟩
  let g := (((c.repeated (d+1)).flip.repeated b).flip).gate
  let t : Paired (Anchor.test (A := R) (d+1) b) :=
    g.pre (fun x : (ℕ × R) × Anchor.Tuple (d+1) => (x.1.1,x.2)) id
  (t.walk a).nz.view (fun x : ℕ × ℕ × _ => x.2.2) id

/-- A valid ordinal can have many more bits than a digit position.
The ledger gives the same price for every row and point at that tag. -/
theorem installed (R : Type) (a d b : ℕ) (hp : 0 < h)
    (ok : i < ((Channels.walk R a d b).count h).1) :
    let u := compiled R a d b
    let T := Net.viewTest (Channels.walk R a d b)
    let p := u.bill h i
    (∀ j ∈ u.parts h, 0 < j ∧ j ≤ (T.count h).1) ∧
    (∀ j ∈ p.places, j ≤ h ∧ (Chunk.scale j).1.2 ≤ 2^h) ∧
    (∀ x, (T.row ((h,i),x)).2 = p.price) ∧
    (∀ y, (T.point ((h,i),y)).2 = p.price) := by
  let u := compiled R a d b
  refine ⟨(u.counts hp).2,?_,u.pay h i⟩
  intro j e
  have bound := u.limit ok j e
  rw [Chunk.scale_eq]
  exact ⟨bound,Nat.pow_le_pow_right (by decide) bound⟩

end GMP.Queries.OffsetChecks
