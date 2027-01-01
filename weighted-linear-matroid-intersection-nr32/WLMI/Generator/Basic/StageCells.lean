import WLMI.SetupHeight.Transport
import WLMI.Generator.SetupStart
import WLMI.Generator.Basic.StageNode
import WLMI.Generator.Basic.StageWarp
import WLMI.Generator.Basic.StageBase

/-!
# Preservation of cost under changes to generated nodes

The translation only touches the constructors in a finite generator.
Two units of slack pay for routing the environment through a sequence.
Rerouting loop inputs costs at most seven more operations per visit.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Setup
open Twin (Tree Instruction Draw)

variable {X Y Z U V A B : SortTag}

variable {C D E : Zone} {f g h : C → ℕ} {m n a b k : ℕ}

namespace Translate
open Model (addCost)
open Gen

variable {α β : Type} {H T : ℕ} {φ : α → α} {ψ : β → β}
  {x y : α × ℕ} {u v : β × ℕ}

def Rel (H : ℕ) (φ : α → α) (x y : α × ℕ) : Prop :=
  y.1 = φ x.1 ∧ y.2 + 2 ≤ H*x.2

theorem cost_out (m : ℕ) (x : α × ℕ) : (addCost m x).1 = x.1 := rfl
theorem cost_fee (m : ℕ) (x : α × ℕ) : (addCost m x).2 = m+x.2 := rfl

theorem Rel.weaken (h : Rel H φ x y) (b : H ≤ T) : Rel T φ x y :=
  ⟨h.1,h.2.trans (Nat.mul_le_mul_right _ b)⟩

theorem Rel.thenRun (h : Rel H φ x y) {p q : α → β × ℕ}
    (g : ∀ a, Rel H ψ (p a) (q (φ a))) :
    Rel H ψ (addCost x.2 (p x.1)) (addCost (1+y.2+1) (q y.1)) := by
  rw [h.1]
  refine ⟨(g _).1,?_⟩
  simp only [addCost,mul_add]
  have := h.2
  have e := (g x.1).2
  omega

theorem Rel.both (a : Rel H φ x y) (b : Rel H ψ u v) :
    Rel H (fun t : α × β => (φ t.1,ψ t.2))
      ((x.1,u.1),x.2+u.2+1) ((y.1,v.1),y.2+v.2+1) := by
  refine ⟨Prod.ext a.1 b.1,?_⟩
  simp only [mul_add,mul_one]
  have := a.2
  have := b.2
  omega

theorem Rel.select {c d : Bool × ℕ} (a : Rel H id c d)
    {x₁ y₁ : α × ℕ} (b : Rel H φ x y) (e : Rel H φ x₁ y₁) :
    Rel H φ (addCost (c.2+1) (if c.1 then x else x₁))
      (addCost (d.2+1) (if d.1 then y else y₁)) := by
  rw [a.1, id_eq]
  have := a.2
  have := b.2
  have := e.2
  split <;> simp only [Rel,addCost,b.1,e.1,mul_add,mul_one,true_and] <;> omega

theorem Rel.loop (room : 10 ≤ H) (h : Rel H φ x y)
    {p q : ℕ → α → α × ℕ}
    (step : ∀ k a, Rel H φ (p k a) (q k (φ a))) (n : ℕ) :
    Rel H φ (iterations p x n) (iterations (fun k a => addCost 7 (q k a)) y n) := by
  induction n with
  | zero =>
    refine ⟨h.1,?_⟩
    simp only [iterations,addCost,mul_add,mul_one]
    have := h.2
    omega
  | succ k ih =>
    simp only [iterations,Rel,cost_out,cost_fee,ih.1]
    refine ⟨(step _ _).1,?_⟩
    simp only [mul_add]
    have := ih.2
    have := (step k (iterations p x k).1).2
    omega

theorem Rel.tree (room : 10 ≤ H)
    {g h : ℕ → α → α × ℕ} {p q : ℕ → ℕ → α → α × ℕ}
    {f w : ℕ → ℕ → α → α → α × ℕ}
    (leaf : ∀ i a, Rel H φ (g i a) (h i (φ a)))
    (pivot : ∀ k i a, Rel H φ (p k i a) (q k i (φ a)))
    (merge : ∀ k i a b, Rel H φ (f k i a b) (w k i (φ a) (φ b))) (n i : ℕ) (a : α) :
    Rel H φ (traverse g p f n i a)
      (traverse (fun i x => addCost 7 (h i x)) (fun k i x => addCost 7 (q k i x))
        (fun k i x y => addCost 7 (w k i x y)) n i (φ a)) := by
  induction n generalizing i a with
  | zero =>
    refine ⟨(leaf i a).1,?_⟩
    simp only [Gen.traverse,addCost,mul_add]
    have := (leaf i a).2
    omega
  | succ k ih =>
    have hl := ih (2*i+1) a
    have hp := pivot k i (traverse g p f k (2*i+1) a).1
    have hr := ih (2*i) (p k i (traverse g p f k (2*i+1) a).1).1
    have hm := merge k i (traverse g p f k (2*i+1) a).1
      (traverse g p f k (2*i) (p k i (traverse g p f k (2*i+1) a).1).1).1
    simp only [Gen.traverse,Rel,cost_out,cost_fee,hl.1,hp.1,hr.1]
    refine ⟨hm.1,?_⟩
    simp only [mul_add]
    have := hl.2
    have := hp.2
    have := hr.2
    have := hm.2
    omega

theorem Rel.fold {x' y' : ℕ × ℕ} (a : Rel H id x' y') (h : Rel H φ x y) :
    Rel H φ (addCost (x'.2+1) x) (addCost (y'.2+1) y) := by
  refine ⟨h.1,?_⟩
  simp only [addCost,mul_add,mul_one]
  have := a.2
  have := h.2
  omega

theorem Rel.walk {x' y' : ℕ × ℕ} (a : Rel H id x' y') (b : Rel H ψ u v)
    (h : Rel H φ x y) :
    Rel H φ (addCost (x'.2+u.2+1) x) (addCost (y'.2+v.2+1) y) := by
  refine ⟨h.1,?_⟩
  simp only [addCost,mul_add,mul_one]
  have := a.2
  have := b.2
  have := h.2
  omega

end Translate

end WLMI.Setup
end

/-!
# A structural translation of the generator language

Any local replacement of constructors at polynomial overhead in the scale
extends to a translation of entire generators at the same kind of overhead.
The accumulator and returned handles are translated once, at creation.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Setup
open Twin (Tree Instruction Draw)

variable {X Y Z U V A B : SortTag}

variable {C D E : Zone} {f g h : C → ℕ} {m n a b k : ℕ}

namespace Translate
open Model (addCost)
open Gen

def act (φ : Twin.Tree → Twin.Tree) : (A : SortTag) → A.El → A.El
  | .tree => φ
  | .pair A B => fun x => (act φ A x.1, act φ B x.2)
  | .bit => id
  | .num => id
  | .draw => id

variable {φ : C → Twin.Tree → Twin.Tree}

def Sim (φ : C → Twin.Tree → Twin.Tree) (p : Gen X Y) (q : Gen (C.input ⊠ₛ X) Y)
    (H : C → ℕ) : Prop :=
  ∀ i x, Rel (H i) (act (φ i) Y) (p.run x) (q.run (C.data i,act (φ i) X x))

/-- The translation inherits the bound on source products. Additional
products, chiefly those introduced for alarm budgets, can use the
polylogarithmic overhead as their operand bound. -/
def Preserves (φ : C → Twin.Tree → Twin.Tree) (p : Gen X Y)
    (q : Gen (C.input ⊠ₛ X) Y) (H : C → ℕ) : Prop :=
  ∀ i x k, H i ≤ k → SafeGen k p x → SafeGen k q (C.data i,act (φ i) X x)

def Lift (φ : C → Twin.Tree → Twin.Tree) (p : Gen X Y) : Prop :=
  ∃ (q : Gen (C.input ⊠ₛ X) Y) (H : C → ℕ), Short C H ∧ Sim φ p q H ∧ Preserves φ p q H

def route (q : Gen (B ⊠ₛ X ⊠ₛ Y) Z) : Gen ((B ⊠ₛ X) ⊠ₛ Y) Z :=
  .seq (.pair (.seq (.atom .fst) (.atom .fst))
    (.pair (.seq (.atom .fst) (.atom .snd)) (.atom .snd))) q

theorem route_safe {q : Gen (B ⊠ₛ X ⊠ₛ Y) Z} {b : B.El} {x : X.El} {y : Y.El}
    (h : SafeGen k q (b,x,y)) : SafeGen k (route q) ((b,x),y) :=
  SafeGen.seq.mpr ⟨by simp [WeightBits.SetupBits.charge],h⟩

open WeightBits.SetupBits (history Allowed)

theorem Lift.seq {p : Gen X Y} {q : Gen Y Z} (h : Lift φ p) (e : Lift φ q) :
    Lift φ (p.seq q) := by
  obtain ⟨p',H,s,h,safeh⟩ := h
  obtain ⟨q',T,t,e,safee⟩ := e
  refine ⟨.seq (.pair (.atom .fst) p') q',_,s.add t,?_,?_⟩
  · intro i x
    exact Rel.thenRun (q:=fun a => q'.run (C.data i,a)) (p:=q.run)
      ((h i x).weaken (Nat.le_add_right _ (T i)))
      (fun a => (e i a).weaken (Nat.le_add_left _ (H i)))
  · intro i x k hk hs
    dsimp only at hk
    obtain ⟨hx,hy⟩ := SafeGen.seq.mp hs
    refine SafeGen.seq.mpr ⟨SafeGen.pair.mpr
      ⟨by simp [WeightBits.SetupBits.charge], safeh i x k (by omega) hx⟩,?_⟩
    change SafeGen k q' (C.data i,(p'.run (C.data i,act (φ i) X x)).1)
    rw [(h i x).1]
    exact safee i _ k (by omega) hy

theorem Lift.pair {p : Gen X Y} {q : Gen X Z} (h : Lift φ p) (e : Lift φ q) :
    Lift φ (p.pair q) := by
  obtain ⟨p',H,s,h,safeh⟩ := h
  obtain ⟨q',T,t,e,safee⟩ := e
  refine ⟨.pair p' q',_,s.add t,?_,?_⟩
  · intro i x
    exact Rel.both ((h i x).weaken (Nat.le_add_right _ (T i)))
      ((e i x).weaken (Nat.le_add_left _ (H i)))
  · intro i x k hk hs
    dsimp only at hk
    obtain ⟨hx,hy⟩ := SafeGen.pair.mp hs
    exact SafeGen.pair.mpr ⟨safeh i x k (by omega) hx,safee i x k (by omega) hy⟩

theorem Lift.branch {c : Gen X .bit} {p q : Gen X Y}
    (b : Lift φ c) (h : Lift φ p) (e : Lift φ q) :
    Lift φ (c.branch p q) := by
  obtain ⟨c',R,r,b,safeb⟩ := b
  obtain ⟨p',H,s,h,safeh⟩ := h
  obtain ⟨q',T,t,e,safee⟩ := e
  refine ⟨.branch c' p' q',_,(r.add s).add t,?_,?_⟩
  · intro i x
    exact Rel.select (H:=R i+H i+T i) ((b i x).weaken (by omega))
      ((h i x).weaken (by omega)) ((e i x).weaken (by omega))
  · intro i x k hk hs
    dsimp only at hk
    obtain ⟨hx,hy⟩ := SafeGen.branch.mp hs
    refine SafeGen.branch.mpr ⟨safeb i x k (by omega) hx,?_⟩
    have he : (c'.run (C.data i,act (φ i) X x)).1 = (c.run x).1 := (b i x).1
    rw [he]
    by_cases hv : (c.run x).1 = true
    · rw [ite_eq_left hv] at hy ⊢
      exact safeh i x k (by omega) hy
    rw [ite_eq_right hv] at hy ⊢

    exact safee i x k (by omega) hy

theorem Lift.fold {d : Gen X .num} {z : Gen X Y} {p : Gen (X ⊠ₛ .num ⊠ₛ Y) Y}
    (b : Lift φ d) (h : Lift φ z) (e : Lift φ p) :
    Lift φ (d.fold z p) := by
  obtain ⟨d',R,r,b,safeb⟩ := b
  obtain ⟨z',H,s,h,safeh⟩ := h
  obtain ⟨p',T,t,e,safee⟩ := e
  refine ⟨.fold d' z' (route p'),_,((r.add s).add t).add (Short.const 10),?_,?_⟩
  · intro i x
    let B := R i+H i+T i+10
    have v := (b i x).weaken (T:=B) (by unfold B; omega)
    have w := (h i x).weaken (T:=B) (by unfold B; omega)
    simp only [Gen.run,v.1]
    exact v.fold (Rel.loop (p:=fun k a => p.run (x,k,a))
      (q:=fun k a => p'.run (C.data i,act (φ i) X x,k,a)) (by unfold B; omega) w
      (fun k a => (e i (x,k,a)).weaken (by unfold B; omega)) _)
  · intro i x k hk hs
    dsimp only at hk
    rw [SafeGen,history,Allowed.append] at hs ⊢
    refine ⟨safeb i x k (by omega) hs.1,?_⟩
    let y := act (φ i) X x
    have he : (d'.run (C.data i,y)).1 = (d.run x).1 := (b i x).1
    rw [he]
    exact (SafeGen.iter_transport
      (φ:=act (φ i) Y) (f:=fun j a => p.run (x,j,a))
      (g:=fun j a => (route p').run ((C.data i,y),j,a))
      (lf:=fun j a => history p (x,j,a))
      (lg:=fun j a => history (route p') ((C.data i,y),j,a))
      (v:=z.run x) (w:=z'.run (C.data i,y)) (r:=history z' (C.data i,y))
      (h i x).1 (fun j a => (e i (x,j,a)).1) (safeh i x k (by omega))
      (fun j a ha => route_safe (safee i (x,j,a) k (by omega) ha))
      hs.2).2

theorem Lift.walk {d : Gen X .num} {z : Gen X Y} {g : Gen (X ⊠ₛ .num ⊠ₛ Y) Y}
    {p : Gen (X ⊠ₛ .num ⊠ₛ .num ⊠ₛ Y) Y}
    {f : Gen (X ⊠ₛ .num ⊠ₛ .num ⊠ₛ Y ⊠ₛ Y) Y}
    (hd : Lift φ d) (hz : Lift φ z) (hg : Lift φ g) (hp : Lift φ p) (hf : Lift φ f) :
    Lift φ (d.walk z g p f) := by
  obtain ⟨d',D,sd,hd,safehd⟩ := hd
  obtain ⟨z',Z,sz,hz,safehz⟩ := hz
  obtain ⟨g',G,sg,hg,safehg⟩ := hg
  obtain ⟨p',P,sp,hp,safehp⟩ := hp
  obtain ⟨f',F,sf,hf,safehf⟩ := hf
  refine ⟨.walk d' z' (route g') (route p') (route f'),_,
    ((((sd.add sz).add sg).add sp).add sf).add (Short.const 10),?_,?_⟩
  · intro i x
    let B := D i+Z i+G i+P i+F i+10
    have v := (hd i x).weaken (T:=B) (by unfold B; omega)
    have w := (hz i x).weaken (T:=B) (by unfold B; omega)
    let y := act (φ i) X x
    simp only [Gen.run,v.1,w.1]
    refine v.walk w (Rel.tree (φ:=act (φ i) Y)
      (g:=fun j a => g.run (x,j,a)) (h:=fun j a => g'.run (C.data i,y,j,a))
      (p:=fun k j a => p.run (x,k,j,a)) (q:=fun k j a => p'.run (C.data i,y,k,j,a))
      (f:=fun k j a b => f.run (x,k,j,a,b)) (w:=fun k j a b => f'.run (C.data i,y,k,j,a,b))
      (by unfold B; omega) ?_ ?_ ?_ _ _ _)
    · exact fun j a => (hg i (x,j,a)).weaken (by unfold B; omega)
    · exact fun k j a => (hp i (x,k,j,a)).weaken (by unfold B; omega)
    · exact fun k j a b => (hf i (x,k,j,a,b)).weaken (by unfold B; omega)
  · intro i x k hk hs
    dsimp only at hk
    rw [SafeGen,history,Allowed.append,Allowed.append] at hs ⊢
    refine ⟨⟨safehd i x k (by omega) hs.1.1,safehz i x k (by omega) hs.1.2⟩,?_⟩
    let y := act (φ i) X x
    have he : (d'.run (C.data i,y)).1 = (d.run x).1 := (hd i x).1
    rw [he,(hz i x).1]
    exact (SafeGen.walk_transport
      (φ:=act (φ i) Y)
      (f:=fun j a => g.run (x,j,a)) (g:=fun j a => (route g').run ((C.data i,y),j,a))
      (p:=fun l j a => p.run (x,l,j,a)) (q:=fun l j a => (route p').run ((C.data i,y),l,j,a))
      (a:=fun l j a b => f.run (x,l,j,a,b))
      (b:=fun l j a b => (route f').run ((C.data i,y),l,j,a,b))
      (lf:=fun j a => history g (x,j,a))
      (lg:=fun j a => history (route g') ((C.data i,y),j,a))
      (lp:=fun l j a => history p (x,l,j,a))
      (lq:=fun l j a => history (route p') ((C.data i,y),l,j,a))
      (la:=fun l j a b => history f (x,l,j,a,b))
      (lb:=fun l j a b => history (route f') ((C.data i,y),l,j,a,b))
      (fun j a => ⟨(hg i (x,j,a)).1,fun ha => route_safe
        (safehg i (x,j,a) k (by omega) ha)⟩)
      (fun l j a => ⟨(hp i (x,l,j,a)).1,fun ha => route_safe
        (safehp i (x,l,j,a) k (by omega) ha)⟩)
      (fun l j a b => ⟨(hf i (x,l,j,a,b)).1,fun ha => route_safe
        (safehf i (x,l,j,a,b) k (by omega) ha)⟩) hs.2).2

theorem all (h : ∀ {X Y}, ∀ p : Prim X Y, Lift φ (.atom p)) (q : Gen X Y) :
    Lift φ q := by
  induction q with
  | atom p => exact h p
  | seq _ _ s t => exact s.seq t
  | pair _ _ s t => exact s.pair t
  | branch _ _ _ b s t => exact b.branch s t
  | fold _ _ _ b s t => exact b.fold s t
  | walk _ _ _ _ _ b s g p t => exact b.walk s g p t

end Translate

end WLMI.Setup
end

/-! # Applying a constructor translation to generated programs -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Setup
open Twin (Tree Instruction Draw)

variable {X Y Z U V A B : SortTag}

variable {C D E : Zone} {f g h : C → ℕ} {m n a b k : ℕ}

/-- A parameter tuple of indices and flags contains no executable subtrees. -/
def Clean (C : Zone) : Prop :=
  ∀ (i : C) (φ : Twin.Tree → Twin.Tree), Translate.act φ C.input (C.data i) = C.data i

theorem Clean.pick (h : Clean C) (p : C → Prop) : Clean (C.pick p) :=
  fun i φ => h i.val φ

namespace Translate
open Model (addCost)

variable {φ : C → Twin.Tree → Twin.Tree}

/-- Multiplication passes through verbatim with its source bound. -/
def Plain : {A B : SortTag} → Prim A B → Prop
  | _,_,.mul => False
  | _,_,_ => True

def Local (φ : C → Twin.Tree → Twin.Tree) (p : Prim X Y) : Prop :=
  Plain p → ∀ {D : Zone} {j : D → C}, Pull C D j → ∀ x : D → X.El,
    Makes D X (fun i => act (φ (j i)) X (x i)) →
    Makes D Y (fun i => act (φ (j i)) Y (p.eval (x i)))

theorem Local.lift {p : Prim X Y} (h : Local φ p) (hC : ∀ i, C.W i = 1) :
    Lift φ (.atom p) := by
  by_cases ht : Plain p
  case neg =>
    cases p <;> simp only [Plain,not_true_eq_false] at ht
    refine ⟨.seq (.atom .snd) (.atom .mul),_,Short.const 4,?_,?_⟩
    · intro i x; exact ⟨rfl,le_refl _⟩
    · intro i x k _ hx
      exact SafeGen.seq.mpr ⟨by simp [WeightBits.SetupBits.charge],hx⟩
  let j := fun i : C × X.El => i.1
  let v := fun i : C × X.El => act (φ (j i)) X i.2
  let D := C.more X j v
  obtain ⟨q,hq,bq,sq⟩ := h ht (Pull.more X j v) Prod.snd (Makes.extra X j v)
  obtain ⟨k,hk⟩ := bq.bound
  obtain ⟨l,hl⟩ := sq.bound
  refine ⟨.seq (Gen.frame C.dom X) q,_,((Short.const 6).add (Short.scale.pow k)).add
    (Short.scale.pow l),?_,?_⟩
  case refine_2 =>
    intro i x m hm _
    exact SafeGen.seq.mpr ⟨Gen.frame_safe _ _ _,(hl (i,x)).mono
      (show C.S i^l ≤ m from (Nat.le_add_left ..).trans hm)⟩
  intro i x
  refine ⟨hq (i,x),?_⟩
  change 4+(q.run (D.data (i,x))).2+2 ≤ (6+C.S i^k+C.S i^l)*Gen.ticks p
  have b : (q.run (D.data (i,x))).2 ≤ C.W i*C.S i^k := hk (i,x)
  rw [hC,one_mul] at b
  exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (Gen.ticks_pos p))

theorem transform {u : C → X.El} {φ : C → Twin.Tree → Twin.Tree} {t : C → Twin.Tree}
    (base : Clean C) (args : Makes C X u)
    (cells : let D := C.save X u (fun _ => 1) (fun _ => le_rfl)
             ∀ {A B}, ∀ p : Prim A B, Local (C:=D) φ p)
    (e : Emits C t) : Emits C (fun i => φ i (t i)) := by
  let D := C.save X u (fun _ => 1) (fun _ => le_rfl)
  obtain ⟨p,hp,bp,sp⟩ := e
  obtain ⟨q,F,s,h,safe⟩ := Translate.all (φ:=φ) (C:=D)
    (fun p => Local.lift (cells p) (fun _ => rfl)) p
  have ss : Short C F := s
  have hv : Makes C D.input D.data := (Ix.scale.run.pair args)
  obtain ⟨j,hj,bj,sj⟩ := hv.pair (Makes.input C)
  apply Makes.intro (.seq j q) (bj.add (bp.mul ss))
  · refine sj.seq ?_ hj
    obtain ⟨l,sl,hl⟩ := sp
    refine ⟨_,ss.add sl,fun i => ?_⟩
    have hx := safe i (C.data i) (F i+l i) (Nat.le_add_right ..)
      ((hl i).mono (Nat.le_add_left ..))
    rw [base] at hx
    exact hx
  intro i
  simp only [Gen.run,addCost,hj]
  have hh := h i (C.data i)
  rw [base, Rel, hp] at hh
  refine ⟨hh.1,Nat.add_le_add_left ?_ _⟩
  rw [mul_comm]
  exact (Nat.le_add_right _ 2).trans hh.2

end Translate

end WLMI.Setup
end

/-! # Paid generation of the time-equalizing sequences -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Setup.Warp
open Twin (tree Instruction)
open Model

variable {C D E : Zone} {f g h : C → ℕ} {m n a b k : ℕ}
variable {t u v : C → Twin.Tree} {w : C → Cells}

structure Brief (C : Zone) (f : C → ℕ) : Prop where
  run : Makes C .num f
  short : Short C f

theorem Brief.ix (x : Brief C f) : Ix C f := ⟨x.run,x.short.bits⟩
theorem Brief.const (n : ℕ) : Brief C (fun _ => n) := ⟨.num n,.const n⟩
theorem Brief.add (x : Brief C f) (y : Brief C g) : Brief C (fun i => f i+g i) :=
  ⟨x.run.add y.run,x.short.add y.short⟩
theorem Brief.sub (x : Brief C f) (y : Brief C g) : Brief C (fun i => f i-g i) :=
  ⟨x.run.sub y.run,x.short.sub _⟩
theorem Brief.mul (x : Brief C f) (y : Brief C g) : Brief C (fun i => f i*g i) :=
  ⟨x.run.mul y.run y.short.bits,x.short.mul y.short⟩
theorem Brief.pull {j : D → C} (x : Brief C f) (p : Pull C D j) : Brief D (fun i => f (j i)) :=
  ⟨x.run.pull p,x.short.pull p⟩
theorem Brief.pace (x : Brief C f) : Brief C (fun i => Model.pace (f i)) :=
  ⟨((Ix.const 20).mul ((x.ix.add (.const 1)).power 2)).run,
    (Short.const 20).mul ((x.short.add (.const 1)).pow 2)⟩
theorem Brief.toll (x : Brief C f) (k b : ℕ) : Brief C (fun i => Model.toll (f i) k-b) :=
  ((Brief.const k).mul (x.pace.sub (.const 1))).sub (.const b)

theorem Brief.padded (x : Brief C f) : Brief C (fun i => Model.padded (f i) (f i)) := by
  refine ⟨?_,x.pace.short.down fun _ => padded_le _⟩
  have r : Makes C .num (fun i => ∑ k ∈ Finset.range (f i), probeTicks (f i) k (f i)) := by
    apply Makes.iterate (Y:=.num) (v:=fun i t => ∑ k ∈ Finset.range t, probeTicks (f i) k (f i))
      x.run x.short
    · exact (Makes.num 0).change fun _ => by simp
    intro D j a k hk _ lt s
    apply (s.add ((Makes.num 8).add ((Makes.num 3).mul hk.run hk.bits))).change
    intro i
    have hi := lt i
    rw [Finset.sum_range_succ]
    unfold probeTicks
    rw [ite_eq_right (by omega),min_eq_right hi.le,add_zero]
  exact r.add x.run

theorem delay_gen (p : Emits C t) (x : Brief C f) :
    Emits C (fun i => delay (t i) (f i)) := by
  apply Makes.iterate (Y:=.tree) (v:=fun i k => delay (t i) k) x.run x.short p
  intro D j a k _ _ _ s
  exact Emits.seq (Emits.leaf .copy) s

theorem probes_gen (p : Emits C t) (x : Brief C f) :
    Emits C (fun i => probes (t i) (f i) (f i)) := by
  apply Makes.iterate (Y:=.tree) (v:=fun i k => probes (t i) (f i) k) x.run x.short p
  intro D j a k hk y _ s
  have z : Brief D k := ⟨hk.run,y⟩
  have b := ((Brief.const 3).mul (((x.pull a).sub (.const 1)).sub z)).add (.const 1)
  exact Emits.seq (Emits.option (Emits.alarm hk (p.pull a))
    (.leaf .copy) (delay_gen (.leaf .fst) b)) s

theorem uniform_gen (p : Emits C t) (x : Brief C f) (m : ℕ) :
    Emits C (fun i => uniform (t i) (f i-1) (pace (f i)*m-2)) := by
  have y := x.sub (.const 1)
  exact delay_gen (probes_gen p y) (((x.pace.mul (.const m)).sub (.const 2)).sub y.padded)

theorem wrap_gen (p : Emits C t) : Emits C (fun i => wrap (t i)) :=
  delay_gen p (.const 2)

theorem reorder_gen (p : Emits C t) : Emits C (fun i => reorder (t i)) :=
  Emits.seq (Emits.fixed (.pair (.seq (.atom .fst) (.atom .fst))
    (.pair (.seq (.atom .fst) (.atom .snd)) (.atom .snd)))) p

theorem feed_gen (p : Emits C t) (x : Brief C f) :
    Emits C (fun i => feed (t i) (f i)) :=
  delay_gen (reorder_gen (wrap_gen p)) (x.toll 3 7)

end WLMI.Setup.Warp
end

/-! # Construction of the translated nodes, including all scalar probes -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Setup.Warp
open Twin (tree Instruction)
open Model

variable {C D E : Zone} {f g h : C → ℕ} {m n a b k : ℕ}
variable {t u v : C → Twin.Tree} {w : C → Cells}

abbrev Operands : SortTag := .num ⊠ₛ .tree ⊠ₛ .tree ⊠ₛ .tree ⊠ₛ .tree ⊠ₛ .tree ⊠ₛ .tree ⊠ₛ .tree

def payload (U : ℕ) (r : Cells) : Operands.El :=
  (U,r.kzero,r.kone,r.kadd,r.ksub,r.kmul,r.kinv,r.test)

def Loaded (C : Zone) (f : C → ℕ) (w : C → Cells) : Prop :=
  Makes C Operands (fun i => payload (f i) (w i))

theorem Loaded.cell (h : Loaded C f w) (a : Instruction) :
    Emits C (fun i => Warp.cell (w i) a) := by
  unfold Loaded at h
  cases a with
  | kzero => exact h.snd.fst
  | kone => exact h.snd.snd.fst
  | kadd => exact h.snd.snd.snd.fst
  | ksub => exact h.snd.snd.snd.snd.fst
  | kmul => exact h.snd.snd.snd.snd.snd.fst
  | kinv => exact h.snd.snd.snd.snd.snd.snd.fst
  | test => exact h.snd.snd.snd.snd.snd.snd.snd
  | _ => exact Emits.seq (.leaf .snd) (.leaf _)

theorem unary {a : Unary} (x : Brief C f) (w : C → Cells)
    {r : C → ℕ} (p : Makes C .num r) :
    Emits C (fun i => transform (w i) (f i) (.atom (a.make (r i)))) := by
  have u := Emits.seq (.leaf .snd) (p.prim (.unary a))
  have v := uniform_gen u x (a.make 0).ticks
  cases a <;> exact v

theorem binary {a : Binary} (x : Brief C f) (w : C → Cells)
    {r : C → ℕ × ℕ} (p : Makes C (.num ⊠ₛ .num) r) :
    Emits C (fun i => transform (w i) (f i) (.atom (a.make (r i).1 (r i).2))) := by
  have u := Emits.seq (.leaf .snd) (p.prim (.binary a))
  have v := uniform_gen u x (a.make 0 0).ticks
  cases a <;> exact v

set_option maxHeartbeats 1600000 in
theorem nodes {A B : SortTag} (h : Loaded C f w) (s : Short C f)
    (a : Prim A B) :
    Translate.Local (C:=C) (fun i => transform (w i) (f i)) a := by
  intro ht D j g t p
  have b : Loaded D (fun i => f (j i)) (fun i => w (j i)) := Makes.pull h g
  have x : Brief D (fun i => f (j i)) := ⟨Makes.fst b,s.pull g⟩
  cases a with
  | copy => exact p
  | fst => exact p.fst
  | snd => exact p.snd
  | num n => exact .num n
  | bit b => exact .bit b
  | add => exact p.prim .add
  | sub => exact p.prim .sub
  | mul => exact False.elim ht
  | div => exact p.prim .div
  | mod => exact p.prim .mod
  | eq => exact p.prim .eq
  | le => exact p.prim .le
  | empty => exact p.prim .empty
  | fair => exact p.prim .fair
  | both => exact p.prim .both
  | array => exact p.prim .array
  | leaf a => exact uniform_gen (b.cell a) x a.ticks
  | unary a => exact unary (a:=a) x (fun i => w (j i)) p
  | binary a => exact binary (a:=a) x (fun i => w (j i)) p
  | seq => exact Emits.seq (Emits.pair (.leaf .fst) p.fst) p.snd
  | pair => exact delay_gen (Emits.pair (wrap_gen p.fst) (wrap_gen p.snd)) (x.toll 1 2)
  | branch =>
    exact delay_gen (Emits.branch (wrap_gen p.fst) (wrap_gen p.snd.fst)
      (wrap_gen p.snd.snd)) (x.toll 1 2)
  | option =>
    exact delay_gen (Emits.option (wrap_gen p.fst) (delay_gen (wrap_gen p.snd.fst) (.const 7))
      (reorder_gen (wrap_gen p.snd.snd))) (x.toll 2 9)
  | sum =>
    exact delay_gen (Emits.sum (wrap_gen p.fst) (reorder_gen (wrap_gen p.snd.fst))
      (reorder_gen (wrap_gen p.snd.snd))) (x.toll 2 9)
  | table =>
    exact delay_gen ((p.fst.pair (feed_gen p.snd x)).prim .table) (x.toll 1 2)
  | stream =>
    exact delay_gen ((p.fst.pair (Makes.pair (wrap_gen p.snd.fst)
      (feed_gen p.snd.snd x))).prim .stream) (x.toll 2 2)
  | fold =>
    exact delay_gen ((p.fst.pair (Makes.pair (wrap_gen p.snd.fst)
      (feed_gen p.snd.snd x))).prim .fold) (x.toll 1 2)
  | unwind =>
    exact delay_gen (Emits.unwind (wrap_gen p.fst) (wrap_gen p.snd.fst)
      (feed_gen p.snd.snd x)) (x.toll 2 2)
  | repeatUntil =>
    exact delay_gen ((p.fst.pair (Makes.pair (wrap_gen p.snd.fst)
      (feed_gen p.snd.snd x))).prim .repeatUntil) (x.toll 2 2)
  | alarm =>
    exact delay_gen (((x.pace.run.mulLeft p.fst x.pace.short.bits).pair (wrap_gen p.snd)).prim .alarm) (x.toll 5 2)

theorem generate (base : Clean C) (h : Loaded C f w) (s : Short C f)
    (p : Emits C t) : Emits C (fun i => transform (w i) (f i) (t i)) := by
  let D := C.save Operands (fun i => payload (f i) (w i)) (fun _ => 1) (fun _ => le_rfl)
  have b : Loaded D f w := Makes.params D
  exact Translate.transform base h (fun a => nodes b s a) p

end WLMI.Setup.Warp
end
