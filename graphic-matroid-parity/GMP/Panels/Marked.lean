import GMP.Panels.Notice

/-!
# Exact effect of any prefix of simultaneous color retirements
-/

namespace GMP.Panels.Commit

open GMP.Cost Colors Dispatch Stack

variable {R S : Type} {n i d h : ℕ} {U : Finset (Fin n)} {E F : Option (Fin n)}
  {u v w : Front (Fin n)} {b : Book} {x : Fin n} {xs : List (Fin n)}
  {q : Directory S} {C : Catalog q n} {s : Desk S}
  {V : Board (Fin n)} {B : Board R} {name : Fin n → R}
  {g : Board.Copies V B name} {p : B.Path h} {f : Board.Footprints g p u}

structure Marked (f : Board.Footprints g p u) (i : ℕ) (v : Front (Fin n)) : Prop where
  tint : v.tint = u.tint
  active : ∀ x, v.keep x = true ↔ u.keep x = true ∧ ∀ d, d < i → f.Free d x

theorem Marked.start (f : Board.Footprints g p u) : Marked f 0 u := ⟨rfl,by simp⟩

theorem Marked.extend (soFar : Marked f i v) (step : BothRemoved v w (f.fst i) (f.snd i)) :
    Marked f (i+1) w := by
  refine ⟨step.1.trans soFar.tint,?_⟩
  intro a
  rw [step.2,soFar.tint,soFar.active,and_assoc]
  apply and_congr_right
  intro _
  change ((∀ d, d < i → f.Free d a) ∧ f.Free i a) ↔ _
  constructor
  · rintro ⟨prev,now⟩ d hd
    by_cases e : d = i
    · exact e ▸ now
    · exact prev _ (by omega)
  · exact fun all => ⟨fun d hd => all _ (by omega),all _ (by omega)⟩

theorem Marked.same (soFar : Marked f i v) (acc : V.Accurate u) (bound : i ≤ h)
    (a : Fin n) (level : V.level a = i) : v.keep a = u.keep a := by
  apply Bool.eq_iff_iff.mpr
  rw [soFar.active]
  exact ⟨And.left,fun k => ⟨k,fun d hd => f.other acc (by omega) (by omega)⟩⟩

structure Surveyable (b : Book) (x : Fin n) (xs : List (Fin n))
    (L : Fin n → ℕ) (d : ℕ) (U : Finset (Fin n)) : Prop where
  listed : ¬ b.simple x.val → b.Lists x xs
  contents : family b x xs = U
  level : ∀ a ∈ U, L a = d

theorem Voter.ofSurvey (layout : Surveyable b x xs V.level i U)
    (acc : V.Accurate u) (soFar : Marked f i v) (bound : i ≤ h)
    (pending : ∃ a ∈ U, u.keep a = true) (mark : Board.Mark u U E) :
    Voter v V.level i b x xs E := by
  have same (a : Fin n) (ha : a ∈ U) := soFar.same acc bound _ (layout.level _ ha)
  refine ⟨layout.listed,layout.contents.symm ▸ layout.level,?_,?_⟩
  · obtain ⟨a,mem,on⟩ := pending
    rw [layout.contents]
    exact ⟨a,mem,(same _ mem).trans on⟩
  · rw [layout.contents]
    cases mark with
    | single c eq =>
      exact .single c (fun a ha ka => by
        rw [soFar.tint]; exact eq _ ha ((same _ ha).symm.trans ka))
    | several a c l r ka kc diff =>
      exact .several a c l r ((same _ l).trans ka) ((same _ r).trans kc) (by rwa [soFar.tint])

def CanSurvey (g : Board.Copies V B name) (p : B.Path h) (b : Book)
    (order : Order n) (z : Positions (Fin n)) : Prop :=
  ∀ d, d ≤ h →
    Surveyable b (z d).1 (order (z d).1) V.level d (g.siblings (p.pair d).1) ∧
    Surveyable b (z d).2 (order (z d).2) V.level d (g.siblings (p.pair d).2)

theorem Marked.notice {order : Order n} {z : Positions (Fin n)}
    (soFar : Marked f i v) (acc : V.Accurate u) (bound : i ≤ h)
    (valid : Fits C v s) (lev : C.level = V.level) (survey : CanSurvey g p b order z) :
    let t := Commit.notice q ((b,s),i,both Fin.val (z i))
    t.1.1 = b ∧ ∃ w, Fits C w t.1.2 ∧ Marked f (i+1) w ∧
      t.2 + fund C w t.1.2 ≤ fund C v s + noticeCost b (z i) := by
  obtain ⟨l,r⟩ := survey _ bound
  have pos := p.possible i bound
  have a := Voter.ofSurvey l acc soFar bound (g.pending acc pos) (f.left i bound)
  have c := Voter.ofSurvey r acc soFar bound (g.pending acc pos.swap) (f.right i bound)
  rw [← lev] at a c
  have sep := g.colors acc pos (f.left i bound) (f.right i bound)
  obtain ⟨same,w,good,step,pay⟩ := a.notice c sep valid
  exact ⟨same,w,good,soFar.extend step,pay⟩

end GMP.Panels.Commit
