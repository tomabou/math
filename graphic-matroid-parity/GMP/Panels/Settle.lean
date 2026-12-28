import GMP.Panels.Timing

/-!
# Settling old rows before advancing numerical rectangles
-/

namespace GMP.Panels.Commit

open GMP.Cost GMP.Shell Colors Dispatch Stack Ancestry

variable {R S : Type} {n h i price cap : ℕ} {q : Directory S}
  {b c : Book} {a : Buffer} {j : Log} {t t' : Timing} {order : Order n} {o : Owners n}
  {C C' : Catalog q n} {u v w : Front (Fin n)} {s : Desk S}
  {N : Names n R} {V : Board (Fin n)} {B : Board R}
  {g : Board.Copies V B N.unit} {p : B.Path h} {z : Positions (Fin n)}
  {F : Cuts.Forest} {G : Cuts.Scheme F} {f : Cuts.Map n}
  {D D' : Cuts.Dates} {U U' : Finset ℕ}

def bills (o : Owners n) (j : Log) (G : Cuts.Scheme F) (D : Cuts.Dates) (U : Finset ℕ) :=
  unspent o j.1.2 + relay G D U

def barred (o : Owners n) (order : Order n) (f : Cuts.Map n)
    (j : Log) (b : Book) (xs : List (Fin n)) (t t' : Timing) :=
  j.out o order b xs ∪ Cuts.lost f t.2.1 t'.2.1

structure Changes (f : Board.Footprints g p u) (b c : Book)
    (X : Finset (Fin n)) (v : Front (Fin n)) : Prop where
  tint : v.tint = u.tint
  kept : ∀ x, v.keep x = true ↔ u.keep x = true ∧ x ∉ X ∧ ∀ d, d ≤ h → f.Free d x
  layout : c.1 = b.1
  siblings : c.2.1 = b.2.1
  access : ∀ x : Fin n, allowed c.2 x.val = true ↔ allowed b.2 x.val = true ∧ x ∉ X

theorem Changes.ofSteps {m : Board.Footprints g p u} {X : Finset (Fin n)}
    (ret : Marked m (h+1) w) (ban : Restricted w v b c X) : Changes m b c X v := by
  refine ⟨ban.colors.trans ret.tint,?_,ban.layout,ban.siblings,ban.access⟩
  intro x
  rw [ban.pending,ret.active]
  simp only [Nat.lt_succ_iff]
  tauto

def settle (q : Directory S) (x : Machine S) : Run (Machine S) :=
  Cost.bind (retireStack q x) fun y =>
  Cost.bind (fileStack q y) (refreshStack q)

def overheads (b : Book) (z : Positions (Fin n)) (h : ℕ) :=
  notices b z (h+1) 0 + paperwork b (sequenceOf z h) + 136*(h+1) + 13

theorem settle_spec (m : Board.Footprints g p u) (acc : V.Accurate u)
    (fit : Fits C u s) (lev : C.level = V.level) (survey : CanSurvey g p b order z)
    (read : Holds a z h) (loc : Located C b)
    (all : Admitted b order j.2.1 o j.1.2 (sequenceOf z h))
    (ok : Timing.Present G f D U t)
    (plan : Cuts.ScheduleOK G (j.after b (sequenceOf z h)).tally b D (sequenceOf z h) D') :
    let xs := sequenceOf z h
    ∃ U' t' v c s' paid,
      settle q (inputs h a j t b s) = (inputs h a (j.after b xs) t' c s',paid) ∧
      Timing.Present G f D' U' t' ∧ Fits C v s' ∧ (j.log b xs).size = j.1.2.size ∧
      Changes m b c (barred o order f j b xs t t') v ∧
      paid + bills o (j.after b xs) G D' U' + fund C v s' ≤
        bills o j G D U + fund C u s + overheads b z h := by
  obtain ⟨u₁,s₁,k₁,e₁,fit₁,ret,pay₁⟩ := retireStack_spec m acc fit lev survey read j t
  obtain ⟨u₂,b₂,s₂,k₂,e₂,sz,fit₂,ban,pay₂⟩ := fileStack_spec read all fit₁ loc t
  obtain ⟨U',t',v,c,s',k₃,e₃,ok',done,rest,pay₃⟩ :=
    refreshStack_spec ok fit₂ (ban.located loc) read (plan.same ban.layout)
  refine ⟨U',t',v,c,s',k₁+(k₂+k₃+1)+1,?_,ok',done,sz,.ofSteps ret (ban.chain rest),?_⟩
  · simp only [settle,Cost.bind,e₁,e₂,e₃]
  · simp only [budget,bills,Log.after,overheads] at pay₂ ⊢
    omega

end GMP.Panels.Commit
