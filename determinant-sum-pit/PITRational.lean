import PITPoly
import PITPad
import AlgorithmCounters

/-!
# The direct rational program and its bit lengths

The syntax is fixed before the input arrives. Heights, including the
input precision H, occur only in the proof. Changing the instrumentation
preserves the entire syntax, including the two nested searches.
-/

noncomputable section
set_option autoImplicit false
namespace BoundedRank.PIT
open Algorithm Carrier WS
open scoped Classical

variable {F : Type} [Field F] {s d m n g : ℕ}

def ratCost (t : Config s d) (m n H : ℕ) :=
  let g := width t m n
  padCost s m n + (1+gridCost g+1+searchCost t m n g H g+1) + 1

def certRat [Height F] (t : Config s d) (H : ℕ) :
    Cert F (fun p : Problem s m n F => BatchBound H p.2)
      (fun p => answer t (pad p) (naturals F (width t m n))) (ratCost t m n H) := by
  let g := width t m n
  let x := Cert.id (F := F) (P := fun p : Batch s m n F => BatchBound H p)
  let core := (x.pair (certNaturals g)).thenDo (certSearch t H g)
    (fun _ h => ⟨h,naturals_bound F g⟩)
  let a := (certPad F s m n).restrict (Q := fun q => BatchBound H q.2) (fun _ _ => trivial)
  exact a.thenDo core (fun _ h => pad_bound h)

section Erasure

omit [Field F] in
private lemma eraseTab {ι X Y : Type} [Fintype ι] [Index ι]
    {u v : Code F (X × ι) Y} (hu : u = v) : Code.tab u = Code.tab v := by rw [hu]

variable (h h' : Height F) (t : Config s d) (H H' a a' G : ℕ)

theorem erase_starts :
    plain a (letI := h; certStarts (F := F) (m := m) (n := n) (g := g) t H G) =
    plain a' (letI := h'; certStarts (F := F) (m := m) (n := n) (g := g) t H' G) := by
  apply eraseTab
  apply Erase.seq
  · rfl
  exact Erase.seq rfl (Erase.loop rfl (erase_phase h h' t.single t.first H H' a a' G G
    (reach t.single n G m) (reach t.single n G m)))

theorem erase_center (X : ℕ) :
    plain a (letI := h; certCenter (F := F) (m := m) (n := n) (g := g) t H G X) =
    plain a' (letI := h'; certCenter (F := F) (m := m) (n := n) (g := g) t H' G X) := by
  apply Erase.seq
  · exact Erase.two rfl (Erase.seq rfl (erase_saturate F h h' t.combined t.last
      (arrayHeight m m n H X) (arrayHeight m m n H' X) G G g n a a'))
  · rfl

theorem erase_inner (X : ℕ) :
    plain a (letI := h; certInner (F := F) (m := m) (n := n) (g := g) t H G X) =
    plain a' (letI := h'; certInner (F := F) (m := m) (n := n) (g := g) t H' G X) := by
  apply Erase.optCase
  · apply erase_findSmall (X := At s m n g F) (p := fun q => test q.1.1 q.2) (a := a) (a' := a')
    · rfl
    · rfl
  · rfl
  · rfl

theorem erase_try :
    plain a (letI := h; certTry (F := F) (m := m) (n := n) (g := g) t H G) =
    plain a' (letI := h'; certTry (F := F) (m := m) (n := n) (g := g) t H' G) := by
  apply Erase.seq
  · rfl
  apply Erase.seq
  · exact Erase.two rfl (erase_center h h' t H H' a a' G (mixHeight t m n G))
  · exact erase_inner h h' t H H' a a' G (destHeight t n G (mixHeight t m n G))

theorem erase_outer :
    plain a (letI := h; certOuter (F := F) (m := m) (n := n) (g := g) t H G) =
    plain a' (letI := h'; certOuter (F := F) (m := m) (n := n) (g := g) t H' G) := by
  apply Erase.optCase
  · apply erase_findSmall (X := Pool s m n g F) (a := a) (a' := a')
      (p := fun w => trialMix t w.1.1 w.1.2 w.2)
    · rfl
    · exact erase_try h h' t H H' a a' G
  · rfl
  · rfl

theorem erase_rat :
    plain a (letI := h; certRat (F := F) (m := m) (n := n) t H) =
    plain a' (letI := h'; certRat (F := F) (m := m) (n := n) t H') := by
  apply Erase.seq
  · rfl
  apply Erase.seq
  · rfl
  exact Erase.seq (Erase.two rfl (erase_starts h h' t H H' a a' (width t m n)))
    (erase_outer h h' t H H' a a' (width t m n))

end Erasure

def ratCode (t : Config s d) (m n : ℕ) : Code ℚ (Problem s m n ℚ) ℕ :=
  letI := trivialHeight ℚ
  plain (ratCost t m n 0) (certRat (F := ℚ) (m := m) (n := n) t 0)

theorem rat_spec (t : Config s d) {H : ℕ} {p : Problem s m n ℚ} (hp : BatchBound H p.2) :
    let z := (ratCode t m n).run p
    z.value = answer t (pad p) (naturals ℚ (width t m n)) ∧ z.peak ≤ ratCost t m n H := by
  let b := ratCost t m n H
  let u := (certRat (F := ℚ) (m := m) (n := n) t H).lower (direct ℚ b)
  have eq : ratCode t m n = u.code :=
    erase_rat (m := m) (n := n) (trivialHeight ℚ) inferInstance t 0 H (ratCost t m n 0) b
  rw [eq]
  have ok := u.spec le_rfl p hp p ⟨fun _ _ => rfl,fun _ => ⟨rfl,fun _ _ => rfl,fun _ _ _ => rfl⟩⟩
  exact ⟨Eq.symm ok.ok,ok.height⟩

theorem rat_work (t : Config s d) (m n : ℕ) :
    (ratCode t m n).work ≤ ratCost t m n 0 := by
  letI := trivialHeight ℚ
  let b := ratCost t m n 0
  let u := (certRat (F := ℚ) (m := m) (n := n) t 0).lower (direct ℚ b)
  exact u.work_le.trans_eq (Nat.mul_one _)

theorem rat_counters (t : Config s d) (p : Problem s m n ℚ) :
    Counters (ratCode t m n) p ((ratCode t m n).run p) := by
  let b := ratCost t m n 0
  let u := (certRat (F := ℚ) (m := m) (n := n) t 0).lower (direct ℚ b)
  have eq : ratCode t m n = u.code :=
    erase_rat (m := m) (n := n) (trivialHeight ℚ) inferInstance t 0 0 b b
  rw [eq]
  exact counters_of_safe u.safe ⟨fun _ _ => trivial,fun _ => ⟨trivial,fun _ _ => trivial,fun _ _ _ => trivial⟩⟩

def BatchBits (H : ℕ) (p : Batch s m n ℚ) :=
  ∀ j, ratBits (p j).1 ≤ H ∧ InputBits H (p j).2

theorem BatchBits.height {H : ℕ} {p : Batch s m n ℚ} (hb : BatchBits H p) :
    BatchBound H p :=
  fun j => ⟨(ht_le_ratBits _).trans (hb j).1,(hb j).2.height⟩

/-- Bit length of the scalar payload. The explicit index ranges add m+n
to the size parameter. Each entry includes the sign and denominator. -/
def payload (p : Batch s m n ℚ) :=
  ∑ j, (ratBits (p j).1 + (∑ i, ∑ k, ratBits ((p j).2.1 i k)) +
    ∑ a, ∑ i, ∑ k, ratBits ((p j).2.2 a i k))

private lemma le_sum {ι : Type} [Fintype ι] (f : ι → ℕ) (i : ι) : f i ≤ ∑ j, f j :=
  Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem payload_bound (p : Batch s m n ℚ) : BatchBits (payload p) p := by
  intro j
  let a (j : Fin s) (i k : Fin m) := ratBits ((p j).2.1 i k)
  let b (j : Fin s) (l : Fin n) (i k : Fin m) := ratBits ((p j).2.2 l i k)
  have top : ratBits (p j).1 + (∑ i, ∑ k, a j i k) + (∑ l, ∑ i, ∑ k, b j l i k) ≤
      payload p := le_sum (fun j => ratBits (p j).1 + (∑ i, ∑ k, a j i k) +
        ∑ l, ∑ i, ∑ k, b j l i k) j
  refine ⟨(Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans top),?_,?_⟩
  · intro i k
    exact (le_sum (a j i) k).trans ((le_sum (fun i => ∑ k, a j i k) i).trans
      ((Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans top)))
  · intro l i k
    exact (le_sum (b j l i) k).trans ((le_sum (fun i => ∑ k, b j l i k) i).trans
      ((le_sum (fun l => ∑ i, ∑ k, b j l i k) l).trans ((Nat.le_add_left _ _).trans top)))

/-- Correctness uses the same height-instrumented execution as the bit bound. -/
theorem rat_correct {t : Config s d} (cfg : CorrectData t) {p : Problem s m n ℚ}
    (valid : ValidInput d p) :
    ((ratCode t m n).run p).value = if polynomial p = 0 then 1 else 0 := by
  rw [(rat_spec t (p := p) (payload_bound p.2).height).1,← formal_pad]
  have h := answer_correct cfg (pad_valid valid) _ (naturals_injective _)
  by_cases hz : formal (pad p) = 0 <;> simpa [hz] using h

theorem poly_ratCost {U : Type} {size M N H : U → ℕ} (t : Config s d)
    (hm : PBound size M) (hn : PBound size N) (hh : PBound size H) :
    PBound size (fun u => ratCost t (M u) (N u) (H u)) := by
  have g := poly_width t hm hn
  have build := ((PBound.const 1).add (poly_gridCost g)).add (.const 1)
  have core := (build.add (poly_searchCost t hm hn g hh g)).add (.const 1)
  exact ((poly_padCost s hm hn).add core).add (.const 1)

end BoundedRank.PIT
