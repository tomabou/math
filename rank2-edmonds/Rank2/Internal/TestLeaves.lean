import Rank2.Internal.Answers

/-! The outer loop over all labels. A valid representative invokes
exactly the matching shape of the compressed atomic solver. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut
open Polynomial Bundle Prepared
open Forest (Tree)

variable {K : Type} [Field K] [DecidableEq K] {m d h k : ℕ}
    {a : Left m K} {b : Right m K} {C : Mid m K} {T : Tree (Support.all m)}
    {g : Gauge K} {z : Fin d → K} {zero : Fin m}
    {σ f l : Fin m → Fin m} {P : ℕ[X]}
    {q : Pool d m} {w : ℕ → ℕ} {need : Bool}

def testLeaf (q : Pool d m) (zero x : Fin m) : Code (Source d m) (Prediction m) :=
  .cond (select d zero x) (.keep (index d x) (dispatch q)) (noWitness m)

def leafW (m k : ℕ) (w : ℕ → ℕ) := 37+(1+((1+66*m+dispatchW m k w)+(1+m*3)))
def leafH (P : ℕ[X]) (m h d : ℕ) := 12 + subH P m h d

theorem testLeaf_ok (hq : ∀ k hk, AtomCorrect need (q k hk) (w k) P) (hd : 5 < d)
    (hp : Prepared.Valid g h z T a C b)
    (hl : Local a C b (Support.all m)) (ha : Active a b (Support.all m))
    {p : Priority (system hl ha)} (ho : Ordered p σ) (hL : Leaves p f l) (x : Fin m) :
    Answers g (testLeaf q p.root x) (source (packet z T a C b) p σ f l)
      need a C b (selected p.root f l x → Vacant a C b (leaf p.parent f l x))
      (leafW m (leaf p.parent f l x).ncard w) (leafH P m h d) := by
  let V := Vacant a C b (leaf p.parent f l x)
  let H := selected p.root f l x → V
  let X := source (packet z T a C b) p σ f l
  have ht := select_ok g (packet z T a C b) p σ f l x
  by_cases hx : selected p.root f l x
  · obtain ⟨u,hu,hc⟩ := index_ok g (packet z T a C b) ho f l x
    obtain ⟨hat,hli⟩ := hL.atomic hx
    have hn : (leaf p.parent f l x).Nonempty := ⟨_,.inl rfl⟩
    obtain ⟨y,hy,hv⟩ := dispatch_ok hq hd hp hl ha hn hat hli hu p σ f l
    exact ⟨y,(ht.pos hx (hc.keep hy)).weaken (by unfold leafW; omega)
      (by unfold leafH; omega),by rwa [imp_iff_right hx]⟩
  obtain ⟨y,hy,hv⟩ := Answers.empty g (A := Source d m) X need a C b
    (show H from fun h' => False.elim (hx h'))
  exact ⟨y,(ht.neg hx hy).weaken (by unfold leafW; omega)
    (by unfold leafH; omega),hv⟩

def testLeaves (q : Pool d m) (zero : Fin m) : Code (Source d m) (Prediction m) :=
  Answers.loop (testLeaf q zero) (List.finRange m)

def leavesW (m r : ℕ) := (4*m)*r+m+(1+m*3)

theorem testLeaves_ok (hq : ∀ k hk, AtomCorrect need (q k hk) (w k) P) (hd : 5 < d)
    (hp : Prepared.Valid g h z T a C b)
    (hl : Local a C b (Support.all m)) (ha : Active a b (Support.all m))
    {p : Priority (system hl ha)} (ho : Ordered p σ) (hL : Leaves p f l)
    {r : ℕ} (hw : ∀ k ≤ m, leafW m k w ≤ (1+k)*r) :
    Yields g (testLeaves q p.root) (source (packet z T a C b) p σ f l)
      (RightAnswer need a C b) (leavesW m r) (leafH P m h d) := by
  have hs : h ≤ leafH P m h d := by simp only [leafH,subH]; omega
  have hx : Low g (leafH P m h d) (Source d m) (source (packet z T a C b) p σ f l) :=
    ⟨(Gate.low hp).mono hs,⟨⟨fun _ => trivial,fun _ => trivial⟩,fun _ => trivial⟩,
      fun _ => trivial⟩
  have h₁ := Answers.range (testLeaf_ok hq hd hp hl ha ho hL) hx (hp.wide.trans hs)
  have h₂ := h₁.iff (vanishing hl ha hL).symm
  have h₃ : (∑ x, leafW m (leaf p.parent f l x).ncard w) ≤ (4*m)*r := by
    calc
      _ ≤ ∑ x, (1+(leaf p.parent f l x).ncard)*r :=
        Finset.sum_le_sum (fun _ _ => hw _ (slots_le _))
      _ ≤ (4*m)*r := by
        rw [← Finset.sum_mul,Finset.sum_add_distrib]
        apply Nat.mul_le_mul_right
        have := total_leaf_size p.parent f l
        simp
        omega
  exact h₂.weaken (by unfold leavesW; omega) le_rfl

end Rank2.Internal.Cut
