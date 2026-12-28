import GMP.Near.Third.Support

/-! # Turning three independent slots into two unrestricted slots and one listed slot -/

namespace GMP.Near.Third

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed

variable {a b c d i j r : ℕ} {index : ℕ → ℕ} {allow : ℕ → Prop}


abbrev Triple := (ℕ × ℕ) × ℕ
abbrev Quad := (ℕ × ℕ) × ℕ × ℕ

def sum (F : ℕ → Bit) (s : Triple) := F s.1.1 + F s.1.2 + F s.2
def total (F : ℕ → Bit) (q : Quad) := F q.1.1 + F q.1.2 + (F q.2.1 + F q.2.2)

def rotate (index : ℕ → ℕ) (q : Triple) : Triple :=
  if q.2 = 0 then q
  else if index q.1.1 = 0 then
    if index q.1.2 = 0 then q else ((q.1.1,q.2),q.1.2)
  else ((q.2,q.1.2),q.1.1)

structure Good (index : ℕ → ℕ) (allow : ℕ → Prop) (q : Triple) : Prop where
  left : allow q.1.1
  right : allow q.1.2
  last : allow q.2
  known : q.2 = 0 ∨ index q.2 ≠ 0

theorem same (index : ℕ → ℕ) (q : Triple) (F : ℕ → Bit) :
    sum F (rotate index q) = sum F q := by
  unfold rotate
  split_ifs <;> simp only [sum] <;> ac_rfl

theorem resolved (h : Covers index a b c 0) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (u : allow a) (v : allow b) (w : allow c) :
    Good index allow (rotate index ((a,b),c)) := by
  unfold rotate
  simp only [hc,↓reduceIte]
  split
  next e =>
    split
    next f => exact ⟨u,v,w,.inr (three h ab ac bc ha hb hc e f)⟩
    next f => exact ⟨u,w,v,.inr f⟩
  next e => exact ⟨w,v,u,.inr e⟩

theorem free (index : ℕ → ℕ) (u : allow a) (v : allow b) (nil : allow 0) :
    Good index allow (rotate index ((a,b),0)) :=
  ⟨u,v,nil,.inl rfl⟩

end GMP.Near.Third

/-! # Cancel the first repetition or remove the first zero -/

namespace GMP.Near.Third

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed

variable {a b c d i j r : ℕ} {index : ℕ → ℕ} {allow : ℕ → Prop}


def compress (q : Quad) : Triple :=
  let a := q.1.1
  let b := q.1.2
  let c := q.2.1
  let d := q.2.2
  if a=b then ((c,d),0)
  else if a=c then ((b,d),0)
  else if a=d then ((b,c),0)
  else if b=c then ((a,d),0)
  else if b=d then ((a,c),0)
  else if c=d then ((a,b),0)
  else if a=0 then ((b,c),d)
  else if b=0 then ((a,c),d)
  else if c=0 then ((a,b),d)
  else ((a,b),c)

def compressCode : Formula Bit compress := by fixed_formula

def resolve (index : ℕ → ℕ) (q : Quad) := rotate index (compress q)

structure Valid (index : ℕ → ℕ) (allow : ℕ → Prop) (q : Quad) (s : Triple) : Prop extends
    Good index allow s where
  eq : ∀ F : ℕ → Bit, F 0 = 0 → sum F s = total F q

theorem lawful (h : Covers index a b c d) (ha : allow a) (hb : allow b)
    (hc : allow c) (hd : allow d) (nil : allow 0) :
    Good index allow (resolve index ((a,b),c,d)) := by
  simp only [resolve,compress]
  split
  · exact free _ hc hd nil
  next ab =>
    split
    · exact free _ hb hd nil
    next ac =>
      split
      · exact free _ hb hc nil
      next ad =>
        split
        · exact free _ ha hd nil
        next bc =>
          split
          · exact free _ ha hc nil
          next bd =>
            split
            · exact free _ ha hb nil
            next cd =>
              split
              next e =>
                subst a
                exact resolved (congr h (fun _ => by ac_rfl)) bc bd cd (Ne.symm ab) (Ne.symm ac) (Ne.symm ad)
                  hb hc hd
              next ea =>
                split
                next e =>
                  subst b
                  exact resolved (congr h (fun _ => by ac_rfl)) ac ad cd ea (Ne.symm bc) (Ne.symm bd)
                    ha hc hd
                next eb =>
                  split
                  next e =>
                    subst c
                    exact resolved (congr h (fun _ => by ac_rfl)) ab ad bd ea eb (Ne.symm cd) ha hb hd
                  next ec =>
                    have eq := four h ab ac ad bc bd cd ea eb ec
                    subst d
                    exact resolved h ab ac bc ea eb ec ha hb hc

end GMP.Near.Third

/-! # A single equality for all raw incidence bits -/

namespace GMP.Near.Third

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed

variable {a b c d i j r : ℕ} {index : ℕ → ℕ} {allow : ℕ → Prop}


theorem weight (h : Covers index a b c d) (F : ℕ → Bit) (nil : F 0 = 0) :
    sum F (resolve index ((a,b),c,d)) = total F ((a,b),c,d) := by
  rw [resolve,same]
  simp only [compress,total]
  split
  next e =>
    subst b
    simp [sum,nil,CharTwo.add_self_eq_zero]
  next ab =>
    split
    next e =>
      subst c
      simp only [sum,nil,add_zero,add_add_add_comm (F a),CharTwo.add_self_eq_zero,zero_add]
    next ac =>
      split
      next e =>
        subst d
        simp only [sum,nil,add_zero]
        exact (by decide : ∀ x y z : Bit, y+z = x+y+(z+x)) _ _ _
      next ad =>
        split
        next e =>
          subst c
          simp only [sum,nil,add_zero]
          exact (by decide : ∀ x y z : Bit, x+z = x+y+(y+z)) _ _ _
        next bc =>
          split
          next e =>
            subst d
            simp only [sum,nil,add_zero]
            exact (by decide : ∀ x y z : Bit, x+z = x+y+(z+y)) _ _ _
          next bd =>
            split
            next e =>
              subst d
              simp [sum,nil,CharTwo.add_self_eq_zero]
            next cd =>
              split
              next e =>
                subst a
                simp [sum,nil,add_assoc]
              next ea =>
                split
                next e =>
                  subst b
                  simp [sum,nil,add_assoc]
                next eb =>
                  split
                  next e =>
                    subst c
                    simp [sum,nil]
                  next ec =>
                    have := four h ab ac ad bc bd cd ea eb ec
                    simp [sum,this,nil]

theorem valid (h : Covers index a b c d) (ha : allow a) (hb : allow b)
    (hc : allow c) (hd : allow d) (nil : allow 0) :
    Valid index allow ((a,b),c,d) (resolve index ((a,b),c,d)) :=
  ⟨lawful h ha hb hc hd nil,weight h⟩

end GMP.Near.Third

/-!
# Querying the actual sparse directory

For a fixed rectangle number d the table has one word for
each possible original name. Only the populated words require
initialization. The directory stores one-based third-slot indices.
-/

namespace GMP.Near.Third

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed

variable {a b c d i j r : ℕ} {index : ℕ → ℕ} {allow : ℕ → Prop}


abbrev Book := (ℕ × ℕ) × Sparse
def seek (z : Book × ℕ) :=
  let j := z.1.1.1*z.1.1.2+z.2
  if z.2 < z.1.1.1 then Geo.read (z.1.2,j) else 0

def lookup (v : Book) (i : ℕ) := seek (v,i)

def choice (z : Book × Triple) : Triple :=
  if z.2.2 = 0 then z.2 else
  if seek (z.1,z.2.1.1) = 0 then
    if seek (z.1,z.2.1.2) = 0 then z.2 else ((z.2.1.1,z.2.2),z.2.1.2)
  else ((z.2.2,z.2.1.2),z.2.1.1)

def run (z : Book × Quad) : Triple :=
  let q := compress z.2
  choice (z.1,q)

def answer (z : Book × Quad) :=
  let t := run z
  (t.1,if t.2 = 0 then 0 else seek (z.1,t.2))

def seekCode : Formula Bit seek := by fixed_formula [Geo.readFormula]
def choiceCode : Formula Bit choice := by fixed_formula [seekCode]
def runCode : Formula Bit run := by fixed_formula [compressCode,choiceCode]
def answerCode : Formula Bit answer := by fixed_formula [runCode,seekCode]

theorem correct {v : Book} (h : Covers (lookup v) a b c d)
    (ha : allow a) (hb : allow b) (hc : allow c) (hd : allow d) (nil : allow 0) :
    let q : Quad := ((a,b),c,d)
    let t := run (v,q)
    Valid (lookup v) allow q t ∧ (answer (v,q)).1 = t.1 ∧
      (answer (v,q)).2 = if t.2 = 0 then 0 else lookup v t.2 :=
  ⟨valid h ha hb hc hd nil,rfl,rfl⟩

end GMP.Near.Third
