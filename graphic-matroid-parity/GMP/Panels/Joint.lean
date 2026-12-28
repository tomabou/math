import GMP.Panels.RealizePair

/-!
# Simultaneous correctness of the two slots
-/

namespace GMP.Panels.Commit

open GMP.Cost UMP.Root

variable {R S : Type} {n : ℕ}

/-- Both the incoming and the outgoing minor have to survive. -/
structure Joint (A : Table R R) (h d : ℕ) (l p r : Pair R) : Prop where
  inlet : Cross (A p.1) (A p.2) l.1 l.2
  outlet : d < h → Cross (A r.1) (A r.2) p.1 p.2

theorem Joint.flip {A : Table R R} {h d : ℕ} {l p r : Pair R}
    (z : Joint A h d l p r) : Joint A h d l p.swap r :=
  ⟨Cross.swap_columns z.inlet,fun bound => (z.outlet bound).flip⟩

abbrev Order (n : ℕ) := Fin n → List (Fin n)

variable {E : Staged S} {F : Funds S} {N : Names n R} {B : Board R}
  {b : Book} {h d : ℕ} {l p r q : Pair (Fin n)} {s : S} {order : Order n}

def Partners (b : Book) (order : Order n) (p q : Pair (Fin n)) : Prop :=
  Chosen b p.1 (order p.1) q.1 ∧ Chosen b p.2 (order p.2) q.2

/-- At the center the selected second name determines its first
name and the latter has the same incoming column as before. -/
def Paired (B : Board R) (N : Names n R) (b : Book) (order : Order n)
    (p : Pair (Fin n)) : Prop :=
  ∀ y, Chosen b p.2 (order p.2) y → ∃ x : Fin n, x.val = y.val-1 ∧
    Chosen b p.1 (order p.1) x ∧ B.A (N.actual x) = B.A (N.unit p.1)

def Applies (E : Staged S) (F : Funds S) (N : Names n R) (B : Board R) (h : ℕ) (b : Book)
    (order : Order n) (w : Window (Fin n)) (x : Fin n) : Prop :=
  Window.Fits B.A N h w (N.unit x) → Shelf E F N B h b w x (order x)

structure PairAccess (E : Staged S) (F : Funds S) (N : Names n R) (B : Board R)
    (h d : ℕ) (b : Book) (order : Order n) (l p r : Pair (Fin n)) : Prop where
  first : d ≠ h → Applies E F N B h b order (d,(false,p.2),l,r) p.1
  second : d ≠ h → ∀ x, Chosen b p.1 (order p.1) x →
    Applies E F N B h b order (d,(true,x),l,r) p.2
  center : d = h → Applies E F N B h b order (d,(false,p.1),l,r) p.2
  paired : d = h → Paired B N b order p

def pairCost (F : Funds S) (h : ℕ) (b : Book) (p : Pair (Fin n)) :=
  expense F h b p.1 + expense F h b p.2 + 5

def output (F : Funds S) (N : Names n R) (B : Board R)
    (h d : ℕ) (b : Book) (order : Order n) (l p r : Pair (Fin n)) (s : S)
    (z : Run ((Book × S) × Pair ℕ)) : Prop :=
  z.1.1.1 = b ∧ Charge F s z.1.1.2 z.2 (pairCost F h b p) ∧
  ∃ q : Pair (Fin n), z.1.2 = both Fin.val q ∧ Partners b order p q ∧
    Joint B.A h d (both N.actual l) (both N.actual q) (both N.unit r)

variable (a : PairAccess E F N B h d b order l p r) (ok : F.valid s)
  (old : Joint B.A h d (both N.actual l) (both N.unit p) (both N.unit r))

include a ok old

theorem PairAccess.last (endpt : d = h) :
    output F N B h d b order l p r s
      (choose E ((b,s),h,d,both Fin.val l,both Fin.val p,both Fin.val r)) := by
  subst d
  let w : Window (Fin n) := (h,(false,p.1),l,r)
  have fit : Window.Fits B.A N h w (N.unit p.2) := ⟨old.flip.inlet,old.flip.outlet⟩
  obtain ⟨stay,pay,y,out,chosen,next⟩ := (a.center rfl fit).resolve ok fit
  obtain ⟨x,num,partner,common⟩ := a.paired rfl y chosen
  let t := resolve E ((b,s),p.2.val,w.numbers)
  rw [choose_last]
  change output F N B h h b order l p r s ((t.1.1,t.1.2-1,t.1.2),t.2+5)
  change t.1.2 = _ at out
  refine ⟨stay,pay.pad ?_,(x,y),?_,⟨partner,chosen⟩,?_,?_⟩
  · change t.2 + 5 + _ ≤ t.2 + _
    unfold pairCost
    omega
  · simp only [both,out,num]
  · change Cross (B.A (N.actual x)) (B.A (N.actual y)) _ _
    rw [common]
    exact Cross.swap_columns next.inlet
  · exact fun e => (Nat.lt_irrefl _ e).elim

theorem PairAccess.middle (inner : d ≠ h) :
    output F N B h d b order l p r s
      (choose E ((b,s),h,d,both Fin.val l,both Fin.val p,both Fin.val r)) := by
  let w : Window (Fin n) := (d,(false,p.2),l,r)
  have fit : Window.Fits B.A N h w (N.unit p.1) := ⟨old.inlet,old.outlet⟩
  obtain ⟨stay,pay,x,out,chosen,adj⟩ := (a.first inner fit).resolve ok fit
  let t := resolve E ((b,s),p.1.val,w.numbers)
  change t.1.1.1 = b at stay
  change t.1.2 = _ at out
  have bothSlots : t.1.1 = (b,t.1.1.2) := Prod.ext stay rfl
  let z : Window (Fin n) := (d,(true,x),l,r)
  have secondFit : Window.Fits B.A N h z (N.unit p.2) :=
    ⟨Cross.swap_columns adj.inlet,fun g => (adj.outlet g).flip⟩
  obtain ⟨same,paid,y,read,used,bothOK⟩ :=
    (a.second inner x chosen secondFit).resolve pay.valid secondFit
  let v := resolve E ((b,t.1.1.2),p.2.val,z.numbers)
  rw [choose_below E _ _ _ _ _ _ inner]
  change output F N B h d b order l p r s
    (((resolve E (t.1.1,p.2.val,d,(true,t.1.2),both Fin.val l,both Fin.val r)).1.1,t.1.2,
      (resolve E (t.1.1,p.2.val,d,(true,t.1.2),both Fin.val l,both Fin.val r)).1.2),
      t.2+(resolve E (t.1.1,p.2.val,d,(true,t.1.2),both Fin.val l,both Fin.val r)).2+3)
  rw [out,bothSlots]
  change output F N B h d b order l p r s ((v.1.1,x.val,v.1.2),t.2+v.2+3)
  refine ⟨same,(pay.combine paid).pad ?_,(x,y),Prod.ext rfl read,⟨chosen,used⟩,
    Cross.swap_columns bothOK.inlet,fun g => (bothOK.outlet g).flip⟩
  change t.2+v.2+3 + _ ≤ t.2+v.2 + _
  unfold pairCost
  omega

theorem PairAccess.choose :
    output F N B h d b order l p r s
      (Commit.choose E ((b,s),h,d,both Fin.val l,both Fin.val p,both Fin.val r)) := by
  by_cases center : d = h
  · exact a.last ok old center
  · exact a.middle ok old center

end GMP.Panels.Commit
