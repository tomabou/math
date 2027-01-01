import WLMI.Random.Shared
import WLMI.Language.Clock
import WLMI.Random.Runtime

/-!
# Composing randomized subroutines with adaptive inputs

Tape preparation has a separate, structural cost. The postcondition may
also depend on the running time, for amortized analyses.
-/
noncomputable section
namespace WLMI.LV
open Model

structure Jet (K X Y : Type) [Field K] [DecidableEq K] where
  Space : Type
  tape : Source Space
  body : Cmd K (X × Space) Y

namespace Jet
variable {K X Y Z U : Type} [Field K] [DecidableEq K]
  {a b c l t d e r s : ℕ} {x : X} {p : Jet K X Y} {q : Jet K Y Z}
  {P Q : Y → ℕ → Prop} {R : Z → ℕ → Prop}

def run (p : Jet K X Y) (x : X) (w : p.Space) := p.body.run (x,w)

def cost (p : Jet K X Y) := p.tape.cost

def Does (p : Jet K X Y) (l : ℕ) (x : X) (e : ℕ) (P : Y → ℕ → Prop) :=
  let _ := p.tape.space
  Usually (2^l) (fun w : p.Space => P (p.run x w).1 (p.run x w).2) e

def Gives (p : Jet K X Y) (l : ℕ) (x : X) (e t : ℕ) (P : Y → Prop) :=
  p.Does l x e (fun y u => P y ∧ u ≤ t)

theorem Does.weaken (h : p.Does l x e P) (f : ∀ y u, P y u → Q y u) :
    p.Does l x e Q := by
  let _ := p.tape.space
  exact Usually.map h (fun _ => f _ _)

theorem Does.loosen (h : p.Does l x e P) (he : e ≤ d) : p.Does l x d P := by
  let _ := p.tape.space
  exact Usually.loosen h he

theorem Gives.weaken {P Q : Y → Prop} (h : p.Gives l x e a P) (f : ∀ y, P y → Q y)
    (hu : a ≤ b) (he : e ≤ d) : p.Gives l x d b Q :=
  (Does.weaken h (Q:=fun y u => Q y ∧ u ≤ b) (fun y _ h => ⟨f y h.1,h.2.trans hu⟩)).loosen he

theorem Gives.loosen {P : Y → Prop} (h : p.Gives l x e a P)
    (hu : a ≤ b) (he : e ≤ d) : p.Gives l x d b P :=
  h.weaken (fun _ => id) hu he

def link (p : Jet K X Y) (q : Jet K Y Z) : Jet K X Z :=
  ⟨_,p.tape.pair q.tape,
    .seq (.pair (.seq (.pair (.atom .fst) (.seq (.atom .snd) (.atom .fst))) p.body)
      (.seq (.atom .snd) (.atom .snd))) q.body⟩

@[simp] theorem cost_link (p : Jet K X Y) (q : Jet K Y Z) :
    (p.link q).cost = p.cost + q.cost + 1 := rfl

theorem link_run (p : Jet K X Y) (q : Jet K Y Z) (x : X) (u : p.Space) (v : q.Space) :
    (p.link q).run x (u,v) =
      let y := p.run x u
      addCost (4+y.2+2+1) (q.run y.1 v) := by
  simp only [link,run,Cmd.run,Atom.ticks,addCost]

theorem Does.link (hp : p.Does l x a P)
    (hq : ∀ y t, P y t → q.Does l y b (fun z u => R z (4+t+2+1+u))) :
    (p.link q).Does l x (a+b) R := by
  let _ := p.tape.space
  let _ := q.tape.space
  apply Usually.fiber (P:=fun w : p.Space × q.Space =>
    R ((p.link q).run x w).1 ((p.link q).run x w).2) hp
  intro u hu
  simp only [link_run,addCost]
  exact hq _ _ hu

theorem Gives.link {P : Y → Prop} {R : Z → Prop} (hp : p.Gives l x a r P)
    (hq : ∀ y, P y → q.Gives l y b s R) :
    (p.link q).Gives l x (a+b) (r+s+7) R := by
  apply Does.link hp
  rintro y t ⟨hy,ht⟩
  apply Does.weaken (hq y hy)
  rintro z u ⟨hz,hu⟩
  exact ⟨hz,by omega⟩

def input (p : Jet K Y Z) {f : X → Y} (A : Build K f a) : Jet K X Z :=
  ⟨_,p.tape,.seq (.pair (.seq (.atom .fst) A.program) (.atom .snd)) p.body⟩

@[simp] theorem cost_input {f : X → Y} (A : Build K f a) (p : Jet K Y Z) :
    (p.input A).cost = p.cost := rfl

theorem input_run {f : X → Y} (A : Build K f a) (q : Jet K Y Z) (x : X) (u : q.Space) :
    (q.input A).run x u = addCost (1+(A.program.run x).2+1+1) (q.run (f x) u) := by
  simp only [input,run,Cmd.run,Atom.ticks,addCost,(A.spec x).1]

theorem Gives.input {P : Z → Prop} {f : X → Y} (A : Build K f a)
    (h : q.Gives l (f x) e t P) : (q.input A).Gives l x e (a+t+3) P := by
  let _ := q.tape.space
  apply Usually.map h
  intro u hu
  change P ((q.input A).run x u).1 ∧ ((q.input A).run x u).2 ≤ _
  rw [input_run]
  exact ⟨hu.1,by simp only [addCost]; have := (A.spec x).2; have := hu.2; omega⟩

def carry (p : Jet K X Y) : Jet K X (X × Y) :=
  ⟨_,p.tape,.pair (.atom .fst) p.body⟩

@[simp] theorem cost_carry (p : Jet K X Y) : p.carry.cost = p.cost := rfl

theorem carry_run (p : Jet K X Y) (x : X) (w : p.Space) :
    p.carry.run x w = ((x,(p.run x w).1),1+(p.run x w).2+1) := rfl

theorem Gives.carry {P : Y → Prop} (h : p.Gives l x e t P) :
    p.carry.Gives l x e (t+2) (fun y => y.1 = x ∧ P y.2) := by
  let _ := p.tape.space
  apply Usually.map h
  rintro w ⟨hp,ht⟩
  exact ⟨⟨rfl,hp⟩,by rw [carry_run]; omega⟩

def applyB (p : Jet K X Y) {f : Y → Z} (A : Build K f a) : Jet K X Z :=
  ⟨_,p.tape,.seq p.body A.program⟩

@[simp] theorem cost_applyB {f : Y → Z} (A : Build K f a) (p : Jet K X Y) :
    (p.applyB A).cost = p.cost := rfl

theorem applyB_run {f : Y → Z} (A : Build K f a) (p : Jet K X Y) (x : X) (w : p.Space) :
    (p.applyB A).run x w = addCost (p.run x w).2 (A.program.run (p.run x w).1) := rfl

theorem Gives.applyB {f : Y → Z} {P : Y → Prop} {Q : Z → Prop} (A : Build K f a)
    (h : p.Gives l x e t P) (g : ∀ y, P y → Q (f y)) :
    (p.applyB A).Gives l x e (t+a) Q := by
  let _ := p.tape.space
  apply Usually.map h
  intro w hw
  change Q ((p.applyB A).run x w).1 ∧ ((p.applyB A).run x w).2 ≤ _
  rw [applyB_run]
  simp only [addCost,(A.spec _).1]
  exact ⟨g _ hw.1,Nat.add_le_add hw.2 (A.spec _).2⟩

def plain {f : X → Y} (A : Build K f a) : Jet K X Y :=
  ⟨_,.empty,.seq (.atom .fst) A.program⟩
@[simp] theorem cost_plain {f : X → Y} (A : Build K f a) : (plain A).cost = 1 := rfl

theorem plain_ok {f : X → Y} (A : Build K f a) (P : Y → Prop) (h : P (f x)) :
    (plain A).Gives l x e (1+a) P := by
  let _ := (plain A).tape.space
  apply always
  intro w
  simp only [plain,run,Cmd.run,Atom.ticks,addCost,(A.spec _).1]
  exact ⟨h,Nat.add_le_add_left (A.spec _).2 _⟩

def branch {c : X → Bool} (A : Build K c a) (p q : Jet K X Y) : Jet K X Y :=
  ⟨_,p.tape.pair q.tape,
    .branch (.seq (.atom .fst) A.program)
      (.seq (.pair (.atom .fst) (.seq (.atom .snd) (.atom .fst))) p.body)
      (.seq (.pair (.atom .fst) (.seq (.atom .snd) (.atom .snd))) q.body)⟩

@[simp] theorem cost_branch {c : X → Bool} (A : Build K c a) (p q : Jet K X Y) :
    (branch A p q).cost = p.cost + q.cost + 1 := rfl

theorem branch_ok {c : X → Bool} (A : Build K c a) (p q : Jet K X Y) (P : Y → Prop)
    (h : (if c x then p else q).Gives l x e t P) :
    (branch A p q).Gives l x e (a+7+t) P := by
  let _ := p.tape.space
  let _ := q.tape.space
  cases hc : c x with
  | true =>
    simp only [hc,ite_true] at h
    apply (Usually.fiber (a:=e) (b:=0) (Q:=fun u => P (p.run x u).1 ∧ (p.run x u).2 ≤ t)
      (P:=fun z : p.Space × q.Space => P ((branch A p q).run x z).1 ∧
        ((branch A p q).run x z).2 ≤ a+7+t) h ?_).loosen (by omega)
    rintro u ⟨hu,ht⟩
    apply always
    intro v
    simpa only [branch,run,Cmd.run,Atom.ticks,addCost,(A.spec x).1,hc,ite_true]
      using And.intro hu (show 1+(A.program.run x).2+1+(4+(p.run x u).2) ≤ a+7+t by
        have := (A.spec x).2; omega)
  | false =>
    simp only [hc,Bool.false_eq_true,ite_false] at h
    apply (Usually.fiber (a:=0) (b:=e) (Q:=fun _ => True)
      (P:=fun z : p.Space × q.Space => P ((branch A p q).run x z).1 ∧
        ((branch A p q).run x z).2 ≤ a+7+t) (always fun _ => trivial) ?_).loosen (by omega)
    intro u _
    apply Usually.map h
    rintro v ⟨hu,ht⟩
    simpa only [branch,run,Cmd.run,Atom.ticks,addCost,(A.spec x).1,hc,
      Bool.false_eq_true,ite_false] using And.intro hu
      (show 1+(A.program.run x).2+1+(4+(q.run x v).2) ≤ a+7+t by
        have := (A.spec x).2; omega)

end Jet
end WLMI.LV
end

/-! # Rejecting unsuccessful random tapes without paying their full running time -/
noncomputable section
namespace WLMI.LV.Jet
open Model
variable {K X Y Z : Type} [Field K] [DecidableEq K]
  {l t u e : ℕ} {f : X × Y → Option Z}

def guarded (p : Jet K X Y) (t : ℕ) (q : Cmd K (X × Y) (Option Z)) :
    Program K X (Option Z) p.Space :=
  ⟨p.tape, .option (.alarm t p.body) (.atom .nil)
    (.seq (.pair (.seq (.atom .fst) (.atom .fst)) (.atom .snd)) q)⟩

theorem guarded_eq (p : Jet K X Y) (t : ℕ) (q : Build K f u) (x : X) (b : p.Space) :
    ((guarded p t q.program).run x b).1 =
      if (p.run x b).2 ≤ t then f (x,(p.run x b).1) else none := by
  simp only [Program.run,guarded,run,Cmd.run,addCost]
  by_cases h : (p.body.run (x,b)).2 ≤ t <;> simp [h,(q.spec _).1]

theorem guarded_fast (p : Jet K X Y) (t : ℕ) (q : Build K f u) (x : X) :
    Fast (guarded p t q.program) x (p.cost+15+3*t+u) := by
  intro b
  have he := (q.spec (x,(p.body.run (x,b)).1)).2
  simp only [Program.run,guarded,Cmd.run,Atom.ticks,addCost,cost]
  by_cases h : (p.body.run (x,b)).2 ≤ t <;> simp only [h,↓reduceIte] <;> omega

theorem guarded_safe (p : Jet K X Y) (t : ℕ) (q : Build K f u) (x : X) (P : Z → Prop)
    (h : ∀ y z, f (x,y) = some z → P z) :
    Safe (guarded p t q.program) x P := by
  intro b z hz
  rw [guarded_eq p t q] at hz
  split at hz
  · exact h _ z hz
  · contradiction

theorem guarded_success {p : Jet K X Y} [i : Fintype p.Space] {x : X} {P : Y → Prop}
    (q : Build K f u) (h : p.Gives l x e t P) (he : 2*e ≤ 2^l)
    (hy : ∀ y, P y → f (x,y) ≠ none) : Success (guarded p t q.program) x 2 := by
  unfold Gives Does at h
  dsimp only at h
  rw [Subsingleton.elim p.tape.space i] at h
  have hh : Usually (2^l) (fun w => ((guarded p t q.program).run x w).1 ≠ none) e := by
    apply h.map
    rintro b ⟨hp,ht⟩
    rw [guarded_eq p t q,ite_eq_left ht]
    exact hy _ hp
  let a := mass (fun w => ((guarded p t q.program).run x w).1 = none)
  have hm : 2^l*a ≤ e*Fintype.card p.Space := by simpa [Usually,a] using hh
  have hr := Nat.mul_le_mul_right (Fintype.card p.Space) he
  have hz : 2*a ≤ Fintype.card p.Space := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^l by positivity)
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left 2 hm).trans ((Nat.mul_assoc ..).symm.le.trans hr)
  change 2*a+_ ≤ _
  omega

end WLMI.LV.Jet
end

/-!
# Bounded recursion with a final computation on the return path

Each level can retain data for the return computation. Tapes are sampled
up front. A bank of operations pays for the work at the visited levels.
-/
noncomputable section
namespace WLMI.LV.Jet
open Model

variable {K X Y D : Type} [Field K] [DecidableEq K]
  {a b c e l t r : ℕ} {g : D × Y → Y} {f : X → Y}
  {I : X → Prop} {Q : X → Y → Prop} {bank : X → ℕ} {rank : X → ℕ}
  {p : Jet K X ((X × D) ⊕ Y)} {x : X}

def after (q : Jet K X Y) (A : Build K g a) : Jet K ((X × D) ⊕ Y) Y :=
  ⟨_,q.tape,.sum (.atom .fst)
    (.seq (.pair (.seq (.atom .snd) (.atom .snd))
      (.seq (.pair (.seq (.atom .snd) (.atom .fst)) (.seq (.atom .fst) (.atom .snd))) q.body))
      A.program)
    (.atom .snd)⟩

@[simp] theorem cost_after (q : Jet K X Y) (A : Build K g a) :
    (after q A).cost = q.cost := rfl

theorem after_recur (q : Jet K X Y) (A : Build K g a) (d : D) (w : q.Space) :
    (after q A).run (.inl (x,d)) w =
      addCost (3+(2+(5+(q.run x w).2)+1)) (A.program.run (d,(q.run x w).1)) := by
  simp only [after,run,Cmd.run,addCost,Atom.ticks,Nat.add_assoc]
  congr 1; omega

def many (p : Jet K X ((X × D) ⊕ Y)) (A : Build K g a) (B : Build K f b) :
    ℕ → Jet K X Y
  | 0 => plain B
  | k+1 => p.link (after (many p A B k) A)

@[simp] theorem cost_many (p : Jet K X ((X × D) ⊕ Y)) (A : Build K g a) (B : Build K f b)
    (k : ℕ) : (many p A B k).cost = 1 + k*(p.cost+1) := by
  induction k with
  | zero => simp [many]
  | succ k ih => simp only [many,cost_link,cost_after,ih,Nat.succ_mul]; omega

def pays (I : X → Prop) (rank bank : X → ℕ) (Q : X → Y → Prop) (g : D × Y → Y)
    (a : ℕ) (x : X) (s : (X × D) ⊕ Y) (t : ℕ) :=
  match s with
  | .inr y => Q x y ∧ t ≤ bank x
  | .inl (x',d) => I x' ∧ rank x' < rank x ∧ t + a + bank x' ≤ bank x ∧
      ∀ y, Q x' y → Q x (g (d,y))

theorem many_ok (A : Build K g a) (B : Build K f b)
    (h : ∀ x, I x → p.Does l x e (pays I rank bank Q g a x))
    (hi : I x) (hr : rank x < r) :
    (many p A B r).Gives l x (r*e) (bank x+20*r) (Q x) := by
  induction r generalizing x with
  | zero => omega
  | succ r ih =>
    rw [many,Nat.succ_mul,add_comm (r*e)]
    apply Does.link (h x hi)
    intro s t hs
    let q := many p A B r
    let _ := q.tape.space
    cases s with
    | inr y =>
      obtain ⟨hy,ht⟩ := hs
      let _ := (after (many p A B r) A).tape.space
      apply always
      intro w
      change Q x y ∧ 4 + t + 2 + 1 + 4 ≤ _
      exact ⟨hy,by omega⟩
    | inl u =>
      obtain ⟨z,d⟩ := u
      obtain ⟨hz,hz',ht,hy⟩ := hs
      have hh : q.Gives l z (r*e) (bank z+20*r) (Q z) := ih hz (by omega)
      apply Usually.map hh
      intro w hw
      rw [after_recur]
      simp only [addCost,(A.spec _).1]
      refine ⟨hy _ hw.1,?_⟩
      have hc := (A.spec (d,(q.run z w).1)).2
      have hl := hw.2
      change _ + (3+(2+(5+(q.run z w).2)+1) + (A.program.run (d,(q.run z w).1)).2) ≤ _
      omega

end WLMI.LV.Jet
end

/-! # A bounded recursive computation with randomized return operations -/
noncomputable section
namespace WLMI.LV.Jet
open Model

variable {K X Y D : Type} [Field K] [DecidableEq K]
  {a b c e l t r : ℕ} {f : X → Y}
  {I : X → Prop} {Q : X → Y → Prop} {bank : X → ℕ} {rank : X → ℕ}
  {p : Jet K X ((X × D) ⊕ Y)} {x : X}
  {g : Jet K (D × Y) Y}

def back (q : Jet K X Y) (g : Jet K (D × Y) Y) : Jet K ((X × D) ⊕ Y) Y :=
  ⟨_,q.tape.pair g.tape,.sum (.atom .fst)
    (.seq (.pair (.pair (.seq (.atom .snd) (.atom .snd))
      (.seq (.pair (.seq (.atom .snd) (.atom .fst))
        (.seq (.seq (.atom .fst) (.atom .snd)) (.atom .fst))) q.body))
      (.seq (.seq (.atom .fst) (.atom .snd)) (.atom .snd))) g.body)
    (.atom .snd)⟩

@[simp] theorem cost_back (q : Jet K X Y) (g : Jet K (D × Y) Y) :
    (back q g).cost = q.cost+g.cost+1 := rfl

theorem back_run (q : Jet K X Y) (g : Jet K (D × Y) Y) (d : D) (w : q.Space) (v : g.Space) :
    (back q g).run (.inl (x,d)) (w,v) =
      addCost (16+(q.run x w).2) (g.run (d,(q.run x w).1) v) := by
  simp only [back,run,Cmd.run,addCost,Atom.ticks]
  congr 1; omega

def nest (p : Jet K X ((X × D) ⊕ Y)) (g : Jet K (D × Y) Y) (B : Build K f b) :
    ℕ → Jet K X Y
  | 0 => plain B
  | k+1 => p.link (back (nest p g B k) g)

@[simp] theorem cost_nest (p : Jet K X ((X × D) ⊕ Y)) (g : Jet K (D × Y) Y) (B : Build K f b)
    (k : ℕ) : (nest p g B k).cost = 1 + k*(p.cost+g.cost+2) := by
  induction k with
  | zero => simp [nest]
  | succ k ih => simp only [nest,cost_link,cost_back,ih,Nat.succ_mul]; omega

def credit (I : X → Prop) (rank bank : X → ℕ) (Q : X → Y → Prop) (g : Jet K (D × Y) Y)
    (l c a : ℕ) (x : X) (s : (X × D) ⊕ Y) (t : ℕ) :=
  match s with
  | .inr y => Q x y ∧ t ≤ bank x
  | .inl (x',d) => I x' ∧ rank x' < rank x ∧ t + a + bank x' ≤ bank x ∧
      ∀ y, Q x' y → g.Gives l (d,y) c a (Q x)

theorem nest_ok (B : Build K f b)
    (h : ∀ x, I x → p.Does l x e (credit I rank bank Q g l c a x))
    (hi : I x) (hr : rank x < r) :
    (nest p g B r).Gives l x (r*(e+c)) (bank x+30*r) (Q x) := by
  induction r generalizing x with
  | zero => omega
  | succ r ih =>
    rw [nest,Nat.succ_mul,show r*(e+c)+(e+c)=e+(r*(e+c)+c) by omega]
    apply Does.link (h x hi)
    intro s t hs
    let q := nest p g B r
    let _ := q.tape.space
    let _ := g.tape.space
    cases s with
    | inr y =>
      obtain ⟨hy,ht⟩ := hs
      let _ := (back (nest p g B r) g).tape.space
      apply always
      intro w
      change Q x y ∧ 4 + t + 2 + 1 + 4 ≤ _
      exact ⟨hy,by omega⟩
    | inl u =>
      obtain ⟨z,d⟩ := u
      obtain ⟨hz,hz',ht,hy⟩ := hs
      have hh : q.Gives l z (r*(e+c)) (bank z+30*r) (Q z) := ih hz (by omega)
      apply Usually.fiber (P:=fun w : q.Space × g.Space =>
        Q x ((back q g).run (.inl (z,d)) w).1 ∧
          4+t+2+1+((back q g).run (.inl (z,d)) w).2 ≤ bank x+30*(r+1)) hh
      intro w hw
      apply Usually.map (hy _ hw.1)
      intro v hv
      rw [back_run]; simp only [addCost]
      exact ⟨hv.1,by have := hv.2; have := hw.2; omega⟩

end WLMI.LV.Jet
end
