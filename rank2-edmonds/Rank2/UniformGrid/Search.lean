import Rank2.UniformGrid.Compare

/-! The complete ternary search is structural recursion on the number
of unfixed digits. The fixed program does not require a list of words.
The upper bound allows even a full copy of the tag vector at each edge. -/
set_option autoImplicit false
namespace Rank2.UniformGrid
open Grid
open UniformDense (Post Same tick pass)

variable {m k w b : ℕ} {F : Word m → ℕ} {x y z : Tags m}

def place (x : Tags m) (i : Fin m) (t : Tag) : Tags m := x.set i.val t i.isLt

theorem place_self (x : Tags m) (i : Fin m) (t : Tag) : (place x i t).get i = t :=
  Vector.getElem_set_self i.isLt

theorem place_other (x : Tags m) (i : Fin m) (t : Tag) (j : Fin m) (h : i ≠ j) :
    (place x i t).get j = x.get j :=
  Vector.getElem_set_ne i.isLt j.isLt (fun he => h (Fin.ext he))

def Agrees (k : ℕ) (x y : Tags m) : Prop := ∀ i : Fin m, k ≤ i.val → y.get i = x.get i

structure Best (F : Word m → ℕ) (k : ℕ) (x : Tags m) (z : Pick m) : Prop where
  exact : z.1 = F z.2.get
  agrees : Agrees k x z.2
  before : ∀ y : Tags m, Agrees k x y → Ahead z (F y.get,y)

theorem Best.base {z : Pick m} (h : z=(F x.get,x)) : Best F 0 x z := by
  subst z
  refine ⟨rfl,fun _ _ => rfl,fun y hy => ?_⟩
  have e : y=x := by
    ext j hj
    exact congrArg Fin.val (hy ⟨j,hj⟩ (Nat.zero_le _))
  rw [e]
  exact Ahead.refl _

theorem Best.lift {i : Fin m} {t : Tag} {z : Pick m}
    (h : Best F i.val (place x i t) z) : Agrees (i.val+1) x z.2 := by
  intro j hj
  exact (h.agrees _ (by omega)).trans (place_other _ _ _ _ (by omega))

theorem Agrees.place_tag {i : Fin m} (h : Agrees (i.val+1) x y) :
    Agrees i.val (place x i (y.get i)) y := by
  intro j hj
  rcases hj.eq_or_lt with he|hl
  · have : i=j := Fin.ext he
    subst j
    exact (place_self ..).symm
  exact (h _ hl).trans (place_other _ _ _ _ (by omega)).symm

def combine (a b c : Pick m) : Run (Pick m) :=
  pass (better a b) fun z => better z c

theorem combine_ok {i : Fin m} {a b c : Pick m}
    (hu : Best F i.val (place x i 0) a) (hv : Best F i.val (place x i 1) b)
    (hw : Best F i.val (place x i 2) c) :
    Post (combine a b c) (48*m+56) 0 (Best F (i.val+1) x) := by
  unfold combine
  apply Post.mono (w:=24*m+26+4+(24*m+26)) _ (by omega) le_rfl
  apply (better_ok a b).pass (b':=0)
  rintro d ⟨hd,ha,hb⟩
  apply (better_ok d c).imp
  rintro t ⟨ht,h₀,h₁⟩
  have hc : t=a ∨ t=b ∨ t=c := by rcases ht with rfl|rfl <;> tauto
  refine ⟨?_,?_,?_⟩
  · rcases hc with rfl|rfl|rfl
    · exact hu.exact
    · exact hv.exact
    · exact hw.exact
  · rcases hc with rfl|rfl|rfl
    · exact hu.lift
    · exact hv.lift
    · exact hw.lift
  intro y hy
  have hg := Agrees.place_tag hy
  rcases show y.get i = 0 ∨ y.get i = 1 ∨ y.get i = 2 by generalize y.get i = t; fin_cases t <;> decide with e|e|e
  · rw [e] at hg
    exact (h₀.trans ha).trans (hu.before _ hg)
  · rw [e] at hg
    exact (h₀.trans hb).trans (hv.before _ hg)
  rw [e] at hg
  exact h₁.trans (hw.before _ hg)

/-- Allow 8 units per tag on a copy and 16 for choosing the next digit,
updating the word, adjusting the depth and entering the recursive call.
There are three edges at each internal vertex. -/
def search (f : Tags m → Run (Pick m)) (k : ℕ) (h : k ≤ m) (x : Tags m) : Run (Pick m) :=
  match k with
  | 0 => tick 8 (f x)
  | k+1 =>
    let i : Fin m := ⟨k,h⟩
    tick (3*(8*m+16)+12) <|
      pass (search f k (by omega) (place x i 0)) fun a =>
      pass (search f k (by omega) (place x i 1)) fun b =>
      pass (search f k (by omega) (place x i 2)) fun c =>
        combine a b c
termination_by structural k

def overhead (m : ℕ) := 72*m+128

def budget (m w : ℕ) : ℕ → ℕ
  | 0 => w+8
  | k+1 => 3*budget m w k + overhead m

theorem budget_bound (m w k : ℕ) :
    budget m w k + overhead m ≤ 3^k * (w+8+overhead m) := by
  induction k with
  | zero => simp [budget]
  | succ k ih =>
    rw [budget,pow_succ',Nat.mul_assoc]
    omega

theorem search_ok {f : Tags m → Run (Pick m)}
    (hf : ∀ x, Post (f x) w b (fun z => z=(F x.get,x)))
    (k : ℕ) (h : k ≤ m) (x : Tags m) :
    Post (search f k h x) (budget m w k) b (Best F k x) := by
  induction k generalizing x with
  | zero =>
    rw [search,budget,Nat.add_comm]
    exact ((hf x).tick 8).imp fun _ e => Best.base e
  | succ k ih =>
    rw [search,budget]
    let i : Fin m := ⟨k,h⟩
    have h₀ := ih (by omega) (place x i 0)
    have h₁ := ih (by omega) (place x i 1)
    have h₂ := ih (by omega) (place x i 2)
    have hh := h₀.pass (fun a ha => h₁.pass (fun d hd => h₂.pass
      (fun c hc => combine_ok (i:=i) (x:=x) ha hd hc)))
    exact (hh.tick _).mono (by unfold overhead;omega) (by omega)

theorem search_same {f f' : Tags m → Run (Pick m)}
    (hf : ∀ x, Same (f x) (f' x)) (k : ℕ) (h : k ≤ m) (x : Tags m) :
    Same (search f k h x) (search f' k h x) := by
  induction k generalizing x with
  | zero =>
    rw [search,search]
    exact (hf _).tick _
  | succ k ih =>
    rw [search,search]
    apply Same.tick
    exact (ih _ _).pass fun _ => (ih _ _).pass fun _ => (ih _ _).pass fun _ => Same.refl _

theorem Best.canonical {K : Type} [Field K] {n p : ℕ} {a : Data n p m K}
    {z : Pick m} (h : Best (score a) m x z) :
    z.1 - 2*m = Pencil.rank a (Support.all m) ∧ Pencil.First a (active z.2.get) := by
  have hb (c : Word m) : Ahead z (score a c,Vector.ofFn c) := by
    have hh := h.before (Vector.ofFn c) (by intro i hi;omega)
    have he : (Vector.ofFn c).get = c := by funext i; change (Vector.ofFn c)[i.val] = c i; rw [Vector.getElem_ofFn]
    rwa [he] at hh
  rw [h.exact]
  apply UniformGrid.canonical
  · exact fun c => (hb c).1.trans_eq h.exact
  · intro c hc
    have hh := (hb c).2 (hc.trans h.exact.symm)
    have he : (Vector.ofFn c).get = c := by funext i; change (Vector.ofFn c)[i.val] = c i; rw [Vector.getElem_ofFn]
    rwa [he] at hh

end Rank2.UniformGrid
