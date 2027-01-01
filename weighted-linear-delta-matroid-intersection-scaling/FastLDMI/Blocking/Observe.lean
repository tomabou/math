import FastLDMI.Blocking.Relabel

/-!
One test vertex. A single predicate covers both the even root table
and the odd tables with a linear observation on their outgoing vector.
This keeps all pendant-edge eliminations independent of cofactor signs.
-/

namespace FastLDMI.Blocking
open LDMI Pf Finset

variable {U V K : Type} [Field K]

def frame (A : Mat U K) (l : U → K) : Mat (Option U) K
  | none,none => 0
  | none,some j => l j
  | some i,none => -l i
  | some i,some j => A i j

theorem frame_alt {A : Mat U K} (a : Alt A) (l : U → K) : Alt (frame A l) where
  diag i := by cases i <;> simp [frame,a.diag]
  skew i j := by cases i <;> cases j <;> simp [frame]; exact a.skew _ _

variable [DecidableEq U] [Fintype U] {A : Mat U K} {S : Finset U}

def star (S : Finset U) := insert none (S.image some)

omit [Fintype U] in
@[simp] theorem star_none (S : Finset U) : none ∈ star S := mem_insert_self ..
omit [Fintype U] in
@[simp] theorem star_some (i : U) (S : Finset U) : some i ∈ star S ↔ i ∈ S := by
  simp [star]

theorem frame_regular (a : Alt A) (l : U → K) :
    Reg (frame A l) (star S) ↔ ∑ i ∈ S, cof A S i * l i ≠ 0 := by
  let C := frame A l
  let v : Option U → K := C none
  have z : setRow C none v = C := by
    funext x y
    cases x <;> cases y <;> simp [setRow,v,C,frame]
  have d : none ∉ S.image some := by simp
  have e := setRow_pf (frame_alt a l) d v
  rw [z] at e
  have q := Relabel.on_image S (@some U) (Option.some_injective _)
  obtain ⟨r,nz,h⟩ := q.cofs a (frame_alt a l) (by intros; rfl)
  have f : ∑ i ∈ S, cof A S i * l i =
      r * ∑ j ∈ S.image some, v j * cof C (S.image some) j := by
    rw [mul_sum]
    apply q.sum
    intro i hi
    simp only [h,hi,if_true]
    change r * cof C (S.image some) (some i) * v (some i) = _
    ac_rfl
  rw [regular_iff (frame_alt a l),star,e,f]
  simp [nz,sign_ne_zero,C]

variable [Fintype V]

def Observes (A : Mat U K) (rows : U → V → K) (S : Finset U) :
    Option (V → K) → Prop
  | none => Reg A S
  | some z => Reg (frame A (fun i => test z (rows i))) (star S)

variable {rows : U → V → K} {z : Option (V → K)} {x y : U}

theorem observes_test (a : Alt A) (v : V → K) :
    Observes A rows S (some v) ↔ test v (mix rows S (cof A S)) ≠ 0 := by
  rw [Observes,frame_regular a,test_mix]

theorem Observes.row (h : Observes A rows S z) (a : Alt A)
    (xS : x ∈ S) (hide : rows x = 0) : ∃ y ∈ S, Edge A x y := by
  cases z with
  | none => exact Reg.row h a xS
  | some z =>
    obtain ⟨j,hj,w⟩ := Reg.row h (frame_alt a _) ((star_some _ _).mpr xS)
    cases j with
    | none => simp [Edge,frame,hide,test] at w
    | some y => exact ⟨y,(star_some _ _).mp hj,w⟩

theorem observes_leaf (a : Alt A) (xS : x ∈ S) (yS : y ∈ S)
    (edge : Edge A x y) (hide : rows x = 0)
    (only : ∀ j ∈ S, Edge A x j → j = y) :
    Observes A rows S z ↔ Observes A rows (S \ {x,y}) z := by
  cases z with
  | none => exact reg_leaf a xS yS edge only
  | some z =>
    have e : star S \ {some x,some y} = star (S \ {x,y}) := by
      ext i; cases i <;> simp
    rw [Observes,Observes,← e]
    refine reg_leaf (frame_alt a _) ((star_some _ _).mpr xS) ((star_some _ _).mpr yS) edge ?_
    rintro (_|j) hj w
    · simp [Edge,frame,hide,test] at w
    exact congrArg some (only j ((star_some _ _).mp hj) w)

theorem observes_relabel {W : Type} [DecidableEq W] [Fintype W] {B : Mat W K}
    {r : W → V → K} {T : Finset W} {f : U → W}
    (q : Relabel S T f) (a : Alt A) (b : Alt B)
    (e : ∀ i ∈ S, ∀ j ∈ S, A i j = B (f i) (f j))
    (p : ∀ i ∈ S, rows i = r (f i)) :
    Observes A rows S z ↔ Observes B r T z := by
  cases z with
  | none => exact q.reg e
  | some z =>
    rw [observes_test a,observes_test b]
    exact (q.output a b e p).test_iff z

theorem observes_congr {B : Mat U K} {r : U → V → K}
    (a : Alt A) (b : Alt B) (e : ∀ i ∈ S, ∀ j ∈ S, A i j = B i j)
    (p : ∀ i ∈ S, rows i = r i) :
    Observes A rows S z ↔ Observes B r S z :=
  observes_relabel (f := id) ⟨fun _ => id,fun _ _ _ _ => id,fun i hi => ⟨i,hi,rfl⟩⟩ a b e p

end FastLDMI.Blocking
