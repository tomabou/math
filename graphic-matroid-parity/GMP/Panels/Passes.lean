import GMP.Panels.Machine

/-!
# Individual specifications of the five passes
-/

namespace GMP.Panels.Commit

open GMP.Cost GMP.Shell Colors Dispatch Stack Ancestry

variable {R S : Type} {n h i price cap : ℕ} {q : Directory S}
  {b c : Book} {a : Buffer} {j : Log} {t : Timing} {order : Order n} {o : Owners n}
  {C C' : Catalog q n} {u v : Front (Fin n)} {s : Desk S}
  {E : Staged S} {N : Names n R} {V : Board (Fin n)} {B : Board R}
  {g : Board.Copies V B N.unit} {p : B.Path h} {z : Positions (Fin n)}

def funds (C : Catalog q n) (u : Front (Fin n)) (price : ℕ) : Funds S :=
  ⟨C.valid u,C.credit u,price⟩

def inputs (h : ℕ) (a : Buffer) (j : Log) (t : Timing) (b : Book) (s : Desk S) :
    Machine S := ((h,a),(j,t),b,s)

theorem resolveStack_spec {path : V.Path h}
    (reads : ReadsPath E (funds C u price) N B h b order path.pair)
    (k : Board.Restriction V B N.unit)
    (origins : ∀ x, V.level x = 0 → V.source x = true → N.actual x = N.unit x)
    (fit : Fits C u s) (record : Stack.Stored a (path.trace (h+1))) (j : Log) (t : Timing) :
    ∃ a' z s' paid, resolveStack E (inputs h a j t b s) = (inputs h a' j t b s',paid) ∧
      Corridor N B h b order path.pair h z ∧ Holds a' z h ∧ Fits C u s' ∧
      paid + fund C u s' ≤ fund C u s + cost (funds C u price) b path.pair h 0 := by
  let r := Commit.realize E ((h,a),b,s.1)
  obtain ⟨⟨hl,bl⟩,⟨valid,pay⟩,y,corridor,held⟩ :=
    reads.realize k origins fit.service record
  refine ⟨r.1.1.2,y,(r.1.2.2,s.2),r.2,?_,corridor,held,⟨fit.roster,valid,fit.same⟩,?_⟩
  · have hx : r.1.1 = (h,r.1.1.2) := Prod.ext hl rfl
    simp only [inputs,resolveStack,frame]
    rw [hx,bl]
  · simp only [r,funds,fund,potential] at pay ⊢
    omega

theorem retireStack_spec (f : Board.Footprints g p u) (acc : V.Accurate u)
    (fit : Fits C u s) (lev : C.level = V.level) (survey : CanSurvey g p b order z)
    (read : Holds a z h) (j : Log) (t : Timing) :
    ∃ w s' paid, retireStack q (inputs h a j t b s) = (inputs h a j t b s',paid) ∧
      Fits C w s' ∧ Marked f (h+1) w ∧ paid + fund C w s' ≤
      fund C u s + notices b z (h+1) 0 + 2 := by
  let r := families q (h,a,b,s)
  obtain ⟨⟨ha,hb⟩,w,valid,mark,pay⟩ := families_spec f acc fit lev survey read
  refine ⟨w,r.1.2.2,r.2,?_,valid,mark,pay⟩
  have hx : r.1.2 = (b,r.1.2.2) := Prod.ext hb rfl
  simp only [inputs,retireStack,frame,ha]
  rw [hx]

def Log.log (j : Log) (b : Book) (xs : List (Fin n)) :=
  logs b j.1.1 j.1.2 xs

def Log.after (j : Log) (b : Book) (xs : List (Fin n)) : Log :=
  ((j.1.1,j.log b xs),j.2)

def Log.out (j : Log) (o : Owners n) (order : Order n) (b : Book) (xs : List (Fin n)) :=
  exclusions b j.1.1 o order j.1.2 xs

theorem fileStack_spec (read : Holds a z h)
    (admitAll : Admitted b order j.2.1 o j.1.2 (sequenceOf z h))
    (fit : Fits C u s) (loc : Located C b) (t : Timing) :
    let xs := sequenceOf z h
    ∃ w c s' paid,
      fileStack q (inputs h a j t b s) = (inputs h a (j.after b xs) t c s',paid) ∧
      (j.log b xs).size = j.1.2.size ∧ Fits C w s' ∧
      Restricted u w b c (j.out o order b xs) ∧
      paid + budget o (j.log b xs) C w s' ≤
        budget o j.1.2 C u s + (paperwork b xs + 4) := by
  let r := commitSlots q (h,a,j.1,j.2.1,b,s)
  obtain ⟨ha,size,⟨hl,hg⟩,w,valid,rest,pay⟩ := read.commitSlots admitAll fit loc j.1.1
  refine ⟨w,r.1.2.2.2.1,r.1.2.2.2.2,r.2,?_,size,valid,rest,pay⟩
  simp only [Prod.mk.eta] at ha hl hg
  simp only [inputs,fileStack,frame,r,ha,hl,hg,Log.after,Log.log,Prod.mk.eta]

theorem advanceStack_spec (ok : Moves C C' v b z h cap) (read : Holds a z h)
    (fit : Fits C v s) (eq : C'.level = C.level) (price : C'.price = C.price)
    (j : Log) (t : Timing) :
    ∃ s' paid, advanceStack q (inputs h a j t b s) = (inputs h a j t b s',paid) ∧
      Fits C' v s' ∧ paid + fund C' v s' ≤ fund C v s + cap + 37*h + 1 := by
  let r := advance q (h,(a,b),s.1)
  obtain ⟨same,valid,pay⟩ := ok.advance read fit eq price
  refine ⟨(r.1.2,s.2),r.2,?_,valid,pay⟩
  simp only [inputs,advanceStack,frame,r,same]

end GMP.Panels.Commit
