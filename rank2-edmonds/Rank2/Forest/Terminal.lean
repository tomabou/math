import Rank2.Forest.Ratio
import Rank2.Forest.Initial

/-! Restrict the row-space tests to a tree of the atlas, and use the
same pivot set to activate previously zero rows. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Space
open Matrix Internal

variable {m n : ℕ} {I J K : Type} [Field K] {B : Support m}
    {R S : Matrix (Line m) J K} {b a : Right m K}

abbrev Slice (B : Support m) := {i : Line m // B i.1 = true}

def take (B : Support m) (X : Matrix (Line m) J K) : Matrix (Slice B) J K :=
  X.submatrix Subtype.val id

theorem line_factor :
    OnLine B b (actual R) ↔ ∃ r, take B R = take B b * r := by
  constructor
  · intro h
    choose f hf using h
    refine ⟨Matrix.of (fun _ j => f j),?_⟩
    ext i j
    rw [mul_unit,mul_comm]
    exact congrArg (fun v : Vec K => v i.val.2 ()) (hf j i.val.1 i.property)
  · rintro ⟨r,hr⟩ j
    refine ⟨r () j,?_⟩
    intro v hv
    ext u ⟨⟩
    have he := congrArg (fun X => X ⟨(v,u),hv⟩ j) hr
    rw [mul_unit,mul_comm] at he
    exact he

theorem take_mono {A : Support m} (h : Inside B A) (he : OnLine A b (actual R)) :
    OnLine B b (actual R) := by
  intro j
  obtain ⟨x,hx⟩ := he j
  exact ⟨x,fun i hi => hx i (h i hi)⟩

theorem take_active {i : Fin m} {u : Fin 2} (hi : B i = true) (hb : b (i,u) () ≠ 0) :
    (take B b) ⟨(i,u),hi⟩ () ≠ 0 := hb

theorem compare_lines {H : Type} {sets : H → Support m} {p : Slice B}
    {q : ∀ i, Slice (sets i)}
    (hc : ∀ j, B j = true → ∃ i, sets i j = true)
    (hi : ∀ i, Inside (sets i) B)
    (h : ∀ i, OnLine (sets i) b (actual R))
    (hp : take B b p () ≠ 0) (hq : ∀ i, take (sets i) b (q i) () ≠ 0) :
    OnLine B b (actual R) ↔ ∀ i j,
      b p.val () * R (q i).val j - b (q i).val () * R p.val j = 0 := by
  rw [line_factor,← residual_zero hp]
  constructor
  · intro he i j
    let l : Slice B := ⟨(q i).val,hi i _ (q i).property⟩
    have hh := congrArg (fun M => M l j) he
    rw [residual_apply] at hh
    exact hh
  · intro he
    ext u j
    obtain ⟨i,hu⟩ := hc _ u.property
    have hrow := (residual_zero (hq i)).mpr (line_factor.mp (h i))
    have hx := congrArg (fun M => M ⟨u.val,hu⟩ j) hrow
    rw [residual_apply,Matrix.zero_apply] at hx
    change b (q i).val () * R u.val j - b u.val () * R (q i).val j = 0 at hx
    rw [residual_apply,Matrix.zero_apply]
    change b p.val () * R u.val j - b u.val () * R p.val j = 0
    have hz : b (q i).val () ≠ 0 := hq i
    apply mul_left_cancel₀ hz
    rw [mul_zero]
    linear_combination b p.val () * hx + b u.val () * he i j

variable [Fintype I] {Y : Matrix I J K} {e : I → J}

theorem Spans.take (h : Spans Y R) (B : Support m) : Spans Y (Space.take B R) :=
  h.rows Subtype.val

theorem tree_test [DecidableEq I] (hr : Reduced e Y) (h : Spans Y (R-S))
    (hs : OnLine B a (actual S)) {p l : Slice B}
    (hl : a l.val () ≠ 0) (hp : b p.val () ≠ 0) :
    OnLine B b (actual R) ↔
      (residual (take B b) p (take B R)).submatrix id e = 0 ∧
      (defect (take B a) (take B b) p = 0 ∨
        (atRow R l.val).submatrix id e * Y = atRow R l.val) := by
  obtain ⟨r,he⟩ := line_factor.mp hs
  have hm : Spans Y (take B R - take B S) := h.take B
  rw [he] at hm
  exact line_factor.trans (rank_test hr hm (l := l) (p := p) hl hp)

theorem nonzero_pivot [DecidableEq I] {i : Line m}
    (hr : Reduced e Y) (h : Spans Y (R-S)) (hz : ∀ j, S i j = 0)
    (he : ∃ j, R i j ≠ 0) : ∃ k, R i (e k) ≠ 0 := by
  have hrow : Spans Y (atRow R i) := by
    have he' := h.atRow i
    have hh : atRow (R-S) i = atRow R i := by
      ext ⟨⟩ j
      simp [hz]
    exact hh ▸ he'
  by_contra! hh
  have ht : (atRow R i).submatrix id e = 0 := by ext ⟨⟩ j; exact hh j
  obtain ⟨j,hj⟩ := he
  exact hj (congrArg (fun M => M () j) ((hr.zero hrow).mp ht))

variable [Fintype J] [DecidableEq J]
    {C : Mid m K} {v : Matrix J Unit K}
    {D : Support m} {p : Fin m → Fin m} {w : Matrix (Fin n) Unit K} {x : K}

def insert (q : Fin n → J) (w : Matrix (Fin n) Unit K) : Matrix J Unit K :=
  (1 : Matrix J J K).submatrix id q * w

theorem insert_apply (q : Fin n → J) (w : Matrix (Fin n) Unit K)
    (R : Matrix (Line m) J K) :
    R * insert q w = R.submatrix id q * w := by
  rw [insert,← Matrix.mul_assoc,← cols_mul,Matrix.mul_one]

theorem activate {Y : Matrix (Fin n) J K} {q : Fin n → J}
    (hr : Reduced q Y) (h : Spans Y (R-S))
    (hz : ∀ i, D i = false → ∀ j c, S (i,j) c = 0) (hl : Live D (R*v))
    (hs : Activation.Sweep p C (R*v) (R.submatrix id q * w) x)
    (hw : Forest.Hits (R.submatrix id q) w) :
    Distinct R (v + x • insert q w) := by
  intro i hi
  rw [Matrix.mul_add,Matrix.mul_smul,insert_apply]
  apply hs.nonzero
  cases hd : D i
  · right
    obtain ⟨j,c,hc⟩ := hi
    obtain ⟨k,hk⟩ := nonzero_pivot hr h (hz i hd j) ⟨c,hc⟩
    exact hw.distinct i ⟨j,k,hk⟩
  · exact Or.inl (hl i hd)

end Rank2.Forest.Space
