import NR53.Budget

/-! A data-dependent sequence of recursive calls. A returned value
can change the input for the next child. Each visit spends a unit
of credit in addition to the child's own credit. -/
set_option autoImplicit false
noncomputable section
namespace NR53
variable {X Y S F : Type} [Field F] [DecidableEq F]

section

structure FanFold (X Y S : Type) where
  leaf : X → Y
  enter : X × ℕ → ℕ × S
  request : S → X
  resume : S × Y → S
  leave : S → Y
  before : X × ℕ → ℕ
  afterFee : S → ℕ

namespace FanFold
variable (f : FanFold X Y S)

def follow (call : X → Y × ℕ) : ℕ → S → S × ℕ
  | 0, a => (a,0)
  | i+1, a =>
    let b := call (f.request a)
    let c := follow call i (f.resume (a,b.1))
    (c.1,b.2+1+c.2)

def visit : ℕ → X → Y × ℕ
  | 0, x => (f.leaf x,1)
  | d+1, x =>
    let a := f.enter (x,d)
    let b := f.follow (visit d) a.1 a.2
    (f.leave b.1,1+f.before (x,d)+b.2+f.afterFee b.1)

theorem last (call : X → Y × ℕ) (n : ℕ) (a : S) :
    f.follow call (n+1) a =
      let u := f.follow call n a
      let b := call (f.request u.1)
      (f.resume (u.1,b.1),u.2+b.2+1) := by
  induction n generalizing a with
  | zero => simp [follow]
  | succ n ih =>
    rw [follow,ih,follow]
    simp only
    congr 1
    omega

structure Ready (F : Type) [Field F] [DecidableEq F] : Prop where
  bottom : Fixed F f.leaf
  start : Paid F id f.enter (fun x => (f.before x:ℝ))
  call : Fixed F f.request
  join : Fixed F f.resume
  finish : Paid F id f.leave (fun a => (f.afterFee a:ℝ))

def program (l : Code F X Y) (p : Code F (X × ℕ) (ℕ × S))
    (c : Code F S X) (j : Code F (S × Y) S) (e : Code F S Y) : Code F (X × ℕ) Y :=
  .divide l p (.seq .snd c) (.seq (.pair (.seq .fst .snd) .snd) j) (.seq .snd e)

theorem kids (c : Code F S X) (j : Code F (S × Y) S)
    (x : X) (d : ℕ) (run val : X → Y × ℕ)
    (C A B : ℕ) (h : A+B+2 ≤ C)
    (hc : ∀ a, (c.run a).1 = f.request a ∧ (c.run a).2 ≤ A)
    (hj : ∀ z, (j.run z).1 = f.resume z ∧ (j.run z).2 ≤ B)
    (hr : ∀ z, (run z).1 = (val z).1 ∧ (run z).2 ≤ C*(val z).2)
    (a : S) (n : ℕ) :
    let body := fun t : ((X × ℕ) × ℕ) × S =>
      let b := run (c.run t.2).1
      let w := j.run (t.2,b.1)
      (w.1,(c.run t.2).2+b.2+w.2)
    let out := iterations body (x,d) a n
    out.1 = (f.follow val n a).1 ∧ out.2 ≤ 1+C*(f.follow val n a).2 := by
  intro body out
  unfold out
  clear out
  induction n with
  | zero => simp [iterations,follow]
  | succ n ih =>
    rw [iterations,last]
    simp only [ih.1]
    generalize (iterations body (x,d) a n).2 = bill at ih ⊢
    simp only [body,(hc _).1,(hr _).1,(hj _).1,Nat.mul_add,Nat.mul_one]
    refine ⟨trivial,?_⟩
    let r := (f.follow val n a).1
    have tc := (hc r).2
    have tj := (hj (r,(val (f.request r)).1)).2
    have tt := (hr (f.request r)).2
    dsimp only [r] at tc tj tt
    omega

end FanFold

end

/-! The credit of the recursive specification bounds the actual
cost returned by the very same divide program that computes its answer. -/
namespace FanFold
variable {f : FanFold X Y S}

theorem Ready.paid (h : f.Ready F) :
    Paid F (fun i : X × ℕ => i) (fun i => (f.visit i.2 i.1).1)
      (fun i => ((f.visit i.2 i.1).2:ℝ)) := by
  obtain ⟨L,l,hl⟩ := h.bottom
  obtain ⟨p,P,hp⟩ := h.start
  obtain ⟨A,c,hc⟩ := h.call
  obtain ⟨B,j,hj⟩ := h.join
  obtain ⟨e,E,he⟩ := h.finish
  let C := L+P+A+B+E+5
  refine ⟨program l p c j e,C,?_⟩
  rintro ⟨x,d⟩
  let run := descend l.run p.run (Code.run (.seq .snd c))
    (Code.run (.seq (.pair (.seq .fst .snd) .snd) j)) (Code.run (.seq .snd e))
  suffices ∀ n z, (run n z).1 = (f.visit n z).1 ∧ (run n z).2 ≤ C*(f.visit n z).2 from
    ⟨(this d x).1,by change ((run d x).2:ℝ) ≤ C*((f.visit d x).2:ℝ);exact_mod_cast (this d x).2⟩
  intro n
  induction n with
  | zero =>
    intro z
    simp only [run,descend,visit,Nat.mul_one]
    exact ⟨(hl z).1,by unfold C; have : (l.run z).2 ≤ L := (hl z).2;omega⟩
  | succ n ih =>
    intro z
    let u := f.enter (z,n)
    let v := f.follow (f.visit n) u.1 u.2
    have w := f.kids c j z n (run n) (f.visit n) C A B (by unfold C;omega)
      hc hj ih u.2 u.1
    have hp' : (p.run (z,n)).2 ≤ P*f.before (z,n) := by
      exact_mod_cast (show ((_ : ℕ):ℝ) ≤ (_ : ℕ)*((_ : ℕ):ℝ) from (hp (z,n)).2)
    have he' : (e.run v.1).2 ≤ E*f.afterFee v.1 := by
      exact_mod_cast (show ((_ : ℕ):ℝ) ≤ (_ : ℕ)*((_ : ℕ):ℝ) from (he v.1).2)
    have ep : (p.run (z,n)).1 = u := (hp (z,n)).1
    have ee : (e.run v.1).1 = f.leave v.1 := (he v.1).1
    change (descend _ _ _ _ _ (n+1) z).1 = _ ∧ (descend _ _ _ _ _ (n+1) z).2 ≤ _
    rw [descend,visit,ep]
    unfold run at w
    dsimp only at w
    simp only [Code.run,Nat.zero_add] at w ⊢
    rw [w.1]
    refine ⟨ee,?_⟩
    have gp := hp'.trans (Nat.mul_le_mul_right _ (show P ≤ C by unfold C;omega))
    have ge := he'.trans (Nat.mul_le_mul_right _ (show E ≤ C by unfold C;omega))
    simp only [Nat.mul_add,Nat.mul_one]
    dsimp only [v,u] at ge w ⊢
    have : 3 ≤ C := by unfold C;omega
    omega

end FanFold

end NR53
