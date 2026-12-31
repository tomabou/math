import PITResponse
import AlgorithmGrid

/-!
# Deterministic search for a nonzero evaluation

One small grid supplies all probes, mixtures and final trials. The
algorithm has no tests of formal polynomial equality or symbolic rank.
-/

noncomputable section
set_option autoImplicit false
namespace BoundedRank.PIT
open Algorithm
open scoped Classical

structure Config (s d : ℕ) where
  single : Budget d
  first : ℕ
  combined : Budget (d*s)
  last : ℕ

variable {s d m n g : ℕ} {F : Type} [Field F]

def CorrectData (t : Config s d) : Prop :=
  Covers t.single 1 t.first ∧ Covers t.combined (degree s d) t.last

theorem chooseData (s d : ℕ) : ∃ t : Config s d, CorrectData t := by
  obtain ⟨a,k,h⟩ := cover_exists d 1
  obtain ⟨b,l,q⟩ := cover_exists (d*s) (degree s d)
  exact ⟨⟨a,k,b,l⟩,h,q⟩

def width (t : Config s d) (m n : ℕ) :=
  limit t.single n 1 + limit t.combined n (degree s d) + s*m + m + 1

def depth (t : Config s d) := t.last + Nat.log 2 s

def basePoint (t : Config s d) (p : Input m m n F) (a : Fin g → F) : Point n F :=
  (phase t.single t.first (assemble d p a))^[m] 0

def starts (t : Config s d) (p : Batch s m n F) (a : Fin g → F) (j : Fin s) :=
  basePoint t (p j).2 a

def center (t : Config s d) (p : Batch s m n F) (a : Fin g → F)
    (x : Point n F) : Point n F :=
  x + WS.saturate t.combined t.last a (joint (cores d p x))

def test (p : Batch s m n F) (x q : Point n F) : Bool :=
  if decide (total p (x+q) = 0) then false else true

def localTest (t : Config s d) (p : Batch s m n F) (a : Fin g → F) (x : Point n F) : Bool :=
  (WS.findSmall (depth t) a (test p (center t p a x))).elim false (fun _ => true)

def trialMix (t : Config s d) (p : Batch s m n F) (a : Fin g → F)
    (v : Fin s → Point n F) (u : Point s F) : Bool :=
  localTest t p a (mix v u)

/-- 1 means the formal sum vanishes. 0 means an evaluation was nonzero. -/
def answer (t : Config s d) (p : Batch s m n F) (a : Fin g → F) : ℕ :=
  (WS.findSmall (s+1) a (trialMix t p a (starts t p a))).elim 1 (fun _ => 0)

theorem test_iff (p : Batch s m n F) (x q : Point n F) :
    test p x q = true ↔ total p (x+q) ≠ 0 := by simp [test]

theorem local_iff (t : Config s d) (p : Batch s m n F) (a : Fin g → F)
    (x : Point n F) :
    localTest t p a x = true ↔ ∃ q, Small (depth t) (WS.grid a) q ∧
      total p (center t p a x + q) ≠ 0 := by
  have e := WS.findSmall_none (L := depth t) (x := a) (P := test p (center t p a x))
  simp only [test_iff] at e
  unfold localTest
  rw [← not_iff_not,← e]
  cases WS.findSmall (depth t) a (test p (center t p a x)) <;> simp

theorem answer_eq (t : Config s d) (p : Batch s m n F) (a : Fin g → F) :
    answer t p a = if ∃ u, Small (s+1) (WS.grid a) u ∧
      trialMix t p a (starts t p a) u = true then 0 else 1 := by
  unfold answer
  split
  · rename_i h
    have ne := mt (WS.findSmall_none (L := s+1) (x := a)
      (P := trialMix t p a (starts t p a))).mp (not_not.mpr h)
    cases e : WS.findSmall (s+1) a (trialMix t p a (starts t p a)) with
    | none => exact (ne e).elim
    | some => rfl
  · rename_i h
    rw [WS.findSmall_none.mpr h]
    rfl

variable [Infinite F] {t : Config s d} {p : Batch s m n F} {a : Fin g → F}

theorem basePoint_ok (config : CorrectData t) (big : limit t.single n 1 < (WS.grid a).card)
    {q : Input m m n F} (valid : Valid d q) {x : Point n F} (h : (atVal q x).det ≠ 0) :
    (atVal q (basePoint t q a)).det ≠ 0 := by
  rw [← rankDet,Fintype.card_fin]
  have full := (rankDet _).mpr h
  rw [Fintype.card_fin] at full
  have e : (atVal q (basePoint t q a)).rank = target q :=
    iterate_correct config.1 big valid m 0 (Nat.le_add_left _ _)
  rw [e]
  exact le_antisymm (Matrix.rank_le_width _) (full.ge.trans (atVal_le q x))

theorem some_base (config : CorrectData t) (valid : Admissible d p)
    (big : limit t.single n 1 < (WS.grid a).card) (enough : s*m < (WS.grid a).card) :
    ∃ u, Small (s+1) (WS.grid a) u ∧ GoodBase p (mix (starts t p a) u) := by
  let v := starts t p a
  let P (j : Fin s) (u : Point s F) :=
    (∃ x, vals p x j ≠ 0) → vals p (mix v u) j ≠ 0
  have h (j : Fin s) : Along m (P j) :=
    Along.imp _ (mix_deg (det_line (p j).2) v).nonzero
  have e (j : Fin s) : ∃ u, P j u := by
    refine ⟨Pi.single j 1,?_⟩
    rintro ⟨x,hx⟩
    rw [mix_single]
    exact basePoint_ok config big (valid j) hx
  obtain ⟨y,hy⟩ := simultaneous h e
  have grid := Along.finite h
  rw [Fintype.card_fin] at grid
  obtain ⟨u,hu,ok⟩ := grid.grid enough (S := Finset.univ) (x := y) (by simp [On]) hy
  exact ⟨u,⟨Finset.univ,by simp,hu⟩,ok⟩

def weight (p : Batch s m n F) : (Fin s → F) →ₗ[F] F :=
  ∑ j, (p j).1 • LinearMap.proj j

omit [Infinite F] in
lemma weight_vals (p : Batch s m n F) (x : Point n F) : weight p (vals p x) = total p x := by
  simp [weight,LinearMap.sum_apply,total]

theorem local_complete (config : CorrectData t) (valid : Admissible d p)
    (big : limit t.combined n (degree s d) < (WS.grid a).card)
    (enough : m < (WS.grid a).card) {x : Point n F} (good : GoodBase p x)
    (ne : formal p ≠ 0) : localTest t p a x = true := by
  let D := joint (cores d p x)
  let z := WS.saturate t.combined t.last a D
  obtain ⟨_,path⟩ := WS.saturate_ok t.combined t.last a D
  have deg (j : Fin s) : LineDeg m (fun v => vals p v j) := det_line (p j).2
  obtain ⟨b,v,sp,live⟩ := basis_minor deg
  obtain ⟨y,⟨T,lt,on,_⟩,survive⟩ :=
    hit_minor valid good (path.hits config.2 big) b sp (dim_le _) live
  have nz : ∃ u, weight p (vals p u) ≠ 0 := by
    simp only [weight_vals]
    exact not_forall.mp (mt (formal_iff p).mpr ne)
  obtain ⟨i,hi⟩ := minor_separates survive (weight p) nz
  rw [weight_vals] at hi
  obtain ⟨S,hs,os⟩ := sp i
  have sup : On (T ∪ S) (y + v i) := by
    intro j hj
    simp only [Finset.mem_union, not_or] at hj
    rw [Pi.add_apply,on j hj.1,os j hj.2,add_zero]
  have line : Along m (fun q => total p (q + (x+z)) ≠ 0) :=
    (translate_deg (total_line p) _).nonzero
  have witness : total p ((y + v i) + (x+z)) ≠ 0 := by
    rw [show (y + v i) + (x+z) = x+(z+y)+v i by abel]
    exact hi
  obtain ⟨q,hq,nq⟩ := line.grid enough sup witness
  rw [local_iff]
  exact ⟨q,⟨T ∪ S,(Finset.card_union_le _ _).trans_lt (Nat.add_lt_add_of_lt_of_le lt hs),hq⟩,
    by rw [add_comm]; exact nq⟩

theorem answer_correct (config : CorrectData t) (valid : Admissible d p)
    (a : Fin (width t m n) → F) (inj : Function.Injective a) :
    answer t p a = if formal p = 0 then 1 else 0 := by
  have sz := WS.grid_card inj
  unfold width at sz
  rw [answer_eq]
  by_cases z : formal p = 0
  · rw [if_pos z,if_neg]
    rintro ⟨u,_,h⟩
    obtain ⟨q,_,ne⟩ := (local_iff _ _ _ _).mp h
    exact ne ((formal_iff p).mp z _)
  · rw [if_neg z,if_pos]
    obtain ⟨u,hu,good⟩ := some_base (a := a) config valid (by omega) (by omega)
    exact ⟨u,hu,local_complete (a := a) config valid (by omega) (by omega) good z⟩

end BoundedRank.PIT
