import Rank2.Internal.Duel

/-! Scalar nonvanishing is equivalent to a safe displacement whose
*recomputed* predicted row fails a one-site or two-site test. This
version gives the mathematical loop invariant independently of costs. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Bridge
open Pencil Transfer
open Forest (Tree)

variable {m d : ℕ} {K : Type} [Field K] {s : Support m} {T : Tree s}
    {a : Left m K} {b : Right m K} {B S : Mid m K} {u v : Fin m → K}

theorem Duel.finish (h : Duel T a B b u v S)
    {z : Fin d → K} (hz : Function.Injective z) (hn : 112 + 84*m < d)
    (pending : Finset (Fin m)) (e : ∀ i, s i = true → i ∉ pending → u i = v i) :
    ∃ y, Answer T B b y := by
  induction pending using Finset.induction_on generalizing u v S with
  | empty =>
    apply False.elim
    apply h.ne
    funext i
    cases he : s i
    · rw [h.zeroOn i he,h.upperOn i he]
    · exact e i he (by simp)
  | insert r l hr ih =>
    have prev (i) (hi : s i = true) (hne : i ≠ r) (hl : i ∉ l) : u i = v i :=
      e i hi (by simp [hne,hl])
    cases hsr : s r
    · exact ih h (fun i hi hl => prev i hi (fun hn => by subst i; simp [hi] at hsr) hl)
    · obtain ⟨k,hk,hu⟩ := (h.guard r).choose hz (by omega)
      rcases h.advance_or_obstruction hsr hk hu with ⟨D,hD⟩ | ⟨i,j,hi,hj,ho⟩
      · apply ih hD
        intro i hi hl
        by_cases hne : i = r
        · simp [hne]
        · simp [hne,prev i hi hne hl]
      · obtain ⟨y,hy⟩ := obstruction_answer h.lower.safe (trio_le hsr hi hj) ho hz hn
        exact ⟨_,hy.prepend h.zeroOn h.regular⟩

theorem solve (h : Safe T B b) (hw : Witness (T.predicted B b) B b v)
    (hv : Supported s v) {z : Fin d → K} (hz : Function.Injective z)
    (hn : 112 + 84*m < d) : ∃ y, Answer T B b y :=
  (Duel.start h hw hv).finish hz hn Finset.univ (by simp)

theorem restored (a : Left m K) (h : Resolves B (scales u) S) :
    a = moveL B S a - moveL B S a * scales u * B := by
  have e : moveL B S a * scales u = a*S := by
    rw [moveL,Matrix.add_mul,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc S,
      ← Matrix.mul_add,h.right]
  rw [e,moveL,add_sub_cancel_right]

theorem restore_zero (h : Resolves B (scales u) S) (hu : Supported s u)
    (hz : ∀ i, s i = true → row (moveL B S a) i = 0) :
    ∀ i, s i = true → row a i = 0 := by
  have he : moveL B S a * scales u = 0 := by
    ext p q
    rw [scales,Matrix.mul_diagonal]
    cases hq : s q.1
    · rw [hu _ hq,mul_zero]; rfl
    · have hh : moveL B S a p q = 0 := congrFun (congrFun (hz _ hq) p) q.2
      rw [hh,zero_mul]; rfl
  intro i hi
  have eq := restored a h
  rw [he,Matrix.zero_mul,sub_zero] at eq
  rw [eq]
  exact hz i hi

theorem Answer.certifies (h : Answer T B b u) (hs : Safe T B b)
    (t : Fin m → K) : ¬ Vanishes (T.predicted B b) B b s t := by
  rintro hv
  obtain ⟨hu,S,hr,hs',hb⟩ := h
  have hl := (hv.shift le_rfl hu hr 0).local_conditions
  have ht : Forest.Tests s (moveL B S (T.predicted B b)) (advance B S)
      (moveR B S b) (fun _ : Unit => moveR B S b) := ⟨hs'.live,hl,fun _ => hl⟩
  have hz := hs'.edges.failed_probe (fun _ e => e) ht () hb
  exact (hs.active _ T.mem).1 (restore_zero hr hu hz _ T.mem)

theorem certificate_iff (h : Safe T B b) {z : Fin d → K} (hz : Function.Injective z)
    (hn : 112 + 84*m < d) (t : Fin m → K) :
    (∃ y, Answer T B b y) ↔ ¬ Vanishes (T.predicted B b) B b s t := by
  constructor
  · rintro ⟨_,hy⟩; exact hy.certifies h t
  · intro hv
    obtain ⟨k,hk⟩ := witness_grid hv hz (by omega)
    exact solve h hk (deltaPoint_supported _ _ _) hz hn

end Rank2.Internal.Bridge
