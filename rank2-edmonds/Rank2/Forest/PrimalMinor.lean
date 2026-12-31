import Rank2.Forest.PrimalSeek
import Rank2.Large.Test

/-! Recover the two index sets of a nonsingular minor directly from the
sparsity pattern of the selected inverse. The zero-rank case is included. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Primal
open Matrix Run Code Pencil Elim

variable {full : Bool} {n p m r : ℕ} {K : Type} [Field K]
    {A : Matrix (Fin n) (Fin p) K} {P : Matrix (Fin p) (Fin n) K}
    {a : Data n p m K} {s : Support m} {x : Fin m → K}
    {f : Fin r ↪ Fin n} {u : Fin r ↪ Fin p}
    {W : Wire} {g : Gauge K}

theorem named_of_pinned (hP : Pinned A P f u) (i : Fin n) :
    (∃ j, P j i ≠ 0) ↔ i ∈ Set.range f := by
  constructor
  · rintro ⟨j,hj⟩
    by_contra h
    exact hj (hP.offCol i h j)
  · rintro ⟨k,rfl⟩
    by_contra! hz
    have he := hP.onRow k (f k)
    simp [Matrix.mul_apply,hz] at he

theorem realized (hs : Selected full a s x) (hP : Pinned (atPoint a (Support.all m) x) P f u)
    {I : Support n} {J : Support p} (hi : Names I f) (hj : Names J u) :
    Realization full a (r,s,I,J) x := by
  have hr : numeric a (Support.all m) x = r := hP.rank
  have hd : minor a s f u ≠ 0 := by
    intro hz
    apply hP.det
    rw [← hs.at, ← symbolic_eval, Matrix.submatrix_map]
    change ((MvPolynomial.eval x).mapMatrix ((symbolic a s).submatrix f u)).det = 0
    rw [← RingHom.map_det, show ((symbolic a s).submatrix f u).det = 0 from hz,map_zero]
  exact ⟨⟨hr.symm.trans (hs.2.1.trans hs.1.eq),hs.1,f,u,hi,hj,hd⟩,hr,hs.2.2,
    f,u,hi,hj,hP.det⟩

variable [DecidableEq K] {b : W K}

def nonempty (q : Fin n → Code W Scalar) : List (Fin n) → Code W Flag
  | [] => .flag false
  | j :: l => .cond (.isZero (q j)) (nonempty q l) (.flag true)

theorem nonempty_ok {q : Fin n → Code W Scalar} {v : Fin n → K}
    (hq : ∀ i, Meets ((q i).run (height g) b) (v i) 4 0)
    (l : List (Fin n)) :
    Large.Tests (nonempty q l) (height g) b (∃ i ∈ l, v i ≠ 0) (l.length*6+1) 0 := by
  induction l with
  | nil => exact ⟨false,by simp,⟨rfl,le_rfl,le_rfl⟩⟩
  | cons j l ih =>
    rw [nonempty, List.length_cons, Nat.succ_mul]
    have ht := Large.Tests.zero (hq j)
    by_cases he : v j = 0
    · obtain ⟨f,hf,hm⟩ := ih
      refine ⟨f, hf.trans ?_,(cond_meets (p := nonempty q l) (q := .flag true)
        (ht.yes he) hm).weaken (by omega) le_rfl⟩
      simp only [List.mem_cons]
      exact ⟨fun ⟨i,hi,hv⟩ => ⟨i,Or.inr hi,hv⟩,fun ⟨i,hi,hv⟩ =>
        ⟨i,hi.resolve_left (fun e => hv (e ▸ he)),hv⟩⟩
    · have ht' : Meets ((.flag true : Code W Flag).run (height g) b) true 1 0 :=
        ⟨rfl,le_rfl,le_rfl⟩
      exact ⟨true,iff_of_true rfl ⟨j,List.mem_cons_self,he⟩,
        (cond_meets (p := nonempty q l) (q := .flag true) (ht.no he) ht').weaken
          (by omega) le_rfl⟩

def tags (q : Fin n → Fin p → Code W Scalar) : Code W (Mask n) :=
  .tab fun i => nonempty (q i) (List.finRange p)

theorem tags_ok {q : Fin n → Fin p → Code W Scalar}
    (hP : Pinned A P f u) (hq : ∀ i j, Meets ((q i j).run (height g) b) (P j i) 4 0) :
    ∃ I, Names I f ∧ Meets ((tags q).run (height g) b) I (n*(p*6+3)) 0 := by
  have he (i : Fin n) := (nonempty_ok (hq i) (List.finRange p)).iff
    (show (∃ j ∈ List.finRange p, P j i ≠ 0) ↔ i ∈ Set.range f by
      simpa using named_of_pinned hP i)
  unfold Large.Tests at he
  choose I hI hm using he
  have ht := Code.tab_meets hm
  rw [List.length_finRange,Fintype.card_fin] at ht
  exact ⟨I,hI,ht⟩

abbrev Label (n p : ℕ) := Both Index (Both (Mask n) (Mask p))

def mark (n p : ℕ) : Code (Answer (Fin n) (Fin p)) (Label n p) :=
  .pair .fst (.pair (tags fun i j => .get .snd j i) (tags fun j i => .get .snd j i))

def markW (n p : ℕ) := n*(p*6+3)+p*(n*6+3)

theorem mark_ok (g : Gauge K) (hs : Selected full a s x)
    (hP : Pivot (atPoint a (Support.all m) x) r P) :
    ∃ I J, Meets ((mark n p).run (height g) (r,P)) (r,I,J) (markW n p) 0 ∧
      Realization full a (r,s,I,J) x := by
  obtain ⟨f,u,h⟩ := hP
  let b : Answer (Fin n) (Fin p) K := (r,P)
  have hq (i : Fin n) (j : Fin p) :
      Meets ((.get .snd j i : Code (Answer (Fin n) (Fin p)) Scalar).run (height g) b)
        (P j i) 4 0 := ⟨rfl,le_rfl,le_rfl⟩
  obtain ⟨I,hI,hm⟩ := tags_ok h hq
  obtain ⟨J,hJ,ht⟩ := tags_ok h.transpose (fun j i => hq i j)
  have hv : Meets ((.fst : Code (Answer (Fin n) (Fin p)) Index).run (height g) b)
      r 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  exact ⟨I,J,(pair_meets hv (pair_meets hm ht)).weaken (by unfold markW;omega) le_rfl,
      realized hs h hI hJ⟩

end Rank2.Primal

