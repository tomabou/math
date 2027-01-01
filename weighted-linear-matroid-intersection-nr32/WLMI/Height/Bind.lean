import WLMI.Height.GuardWide
import WLMI.Height.GuardMaps

/-! # Rejection propagates through the actual randomized program combinators -/
noncomputable section
namespace WLMI.Height.Test
open WLMI.Model WLMI.Model.Build WLMI.LV
variable {K X Y Z : Type} [Field K] [DecidableEq K] {a b c d l : ℕ}

def accept (P : Y → Prop) (o : Option Y) := ∃ y, o = some y ∧ P y

def resume (p : Jet K X (Option Y)) : Jet K (Option X) (Option Y) :=
  ⟨_,p.tape,.option (.atom .fst) (.atom .nil)
    (.seq (.pair (.atom .snd) (.seq (.atom .fst) (.atom .snd))) p.body)⟩

theorem resume_none (p : Jet K X (Option Y)) (v : p.Space) :
    ((resume p).run none v).1 = none := rfl

theorem resume_some (p : Jet K X (Option Y)) (x : X) (v : p.Space) :
    (resume p).run (some x) v = addCost 7 (p.run x v) := by
  simp only [resume,Jet.run,Cmd.run,Atom.ticks,addCost]
  congr 1
  omega

def bind (p : Jet K X (Option Y)) (q : Jet K Y (Option Z)) := p.link (resume q)

@[simp] theorem cost_bind (p : Jet K X (Option Y)) (q : Jet K Y (Option Z)) :
    (bind p q).cost = p.cost+q.cost+1 := rfl

theorem bind_run (p : Jet K X (Option Y)) (q : Jet K Y (Option Z))
    (x : X) (u : p.Space) (v : q.Space) :
    ((bind p q).run x (u,v)).1 =
      (p.run x u).1.bind (fun y => (q.run y v).1) := by
  change ((resume q).run (p.run x u).1 v).1 = _
  cases (p.run x u).1
  · exact resume_none q v
  · rw [resume_some]; rfl

def tagCode : Build K (fun z : X × Option Y => z.2.map (Prod.mk z.1)) 20 := by
  apply Build.limit
  · exact mapO (atom .snd) (pair (atom .fst).proj₁ (atom .snd))
  · decide

def retain (p : Jet K X (Option Y)) := p.carry.applyB tagCode

@[simp] theorem cost_retain (p : Jet K X (Option Y)) : (retain p).cost = p.cost := rfl

theorem retain_run (p : Jet K X (Option Y)) (x : X) (u : p.Space) :
    ((retain p).run x u).1 = (p.run x u).1.map (Prod.mk x) := by
  exact ((tagCode (K:=K)).spec (x,(p.run x u).1)).1

variable {x : X} {p : Jet K X (Option Y)} {q : Jet K Y (Option Z)} {P : Y → Prop} {Q : Z → Prop}

theorem resume_ok (hp : p.Gives l x a b P') :
    (resume p).Gives l (some x) a (b+7) P' := by
  let _ := p.tape.space
  apply Usually.map hp
  intro u hu
  change P' ((resume p).run (some x) u).1 ∧ ((resume p).run (some x) u).2 ≤ _
  rw [resume_some]
  exact ⟨hu.1,by dsimp only [addCost]; have := hu.2; omega⟩

theorem bind_ok (hp : p.Gives l x a b (accept P))
    (hq : ∀ y, P y → q.Gives l y c d (accept Q)) :
    (bind p q).Gives l x (a+c) (b+(d+7)+7) (accept Q) := by
  apply hp.link
  rintro _ ⟨y,rfl,hy⟩
  exact resume_ok (hq y hy)

theorem retain_ok (hp : p.Gives l x a b (accept P)) :
    (retain p).Gives l x a (b+2+20) (accept (fun z => z.1=x ∧ P z.2)) := by
  apply hp.carry.applyB
  rintro ⟨x',y'⟩ ⟨hx,⟨y,hy,hh⟩⟩
  exact ⟨(x',y),by change y' = _ at hy; rw [← hy.symm]; rfl,hx,hh⟩

/-- All tapes, independent of the successful probability event. -/
def Safe (p : Jet K X (Option Y)) (x : X) (P : Y → Prop) :=
  ∀ v : p.Space, ∀ y, (p.run x v).1 = some y → P y

theorem Safe.bind (hp : Safe p x P) (hq : ∀ y, P y → Safe q y Q) : Safe (bind p q) x Q := by
  rintro ⟨u,v⟩ z he
  have he := (bind_run p q x u v).symm.trans he
  rw [Option.bind_eq_some_iff] at he
  obtain ⟨y,hy,hz⟩ := he
  exact hq y (hp u y hy) v z hz

theorem Safe.retain (hp : Safe p x P) : Safe (retain p) x (fun z => z.1=x ∧ P z.2) := by
  intro u z he
  have he := (retain_run p x u).symm.trans he
  rw [Option.map_eq_some_iff] at he
  obtain ⟨y,hy,rfl⟩ := he
  exact ⟨rfl,hp u y hy⟩

end WLMI.Height.Test
end
