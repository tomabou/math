import NR53.ForceBasis
import NR53.FastElimination
import NR53.RatioSelected
import NR53.ForceChosen

/-! Charge the branch guard, elimination, inverse labels and enumeration of retained candidates. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Force
section
open Matrix Finset Elim
variable {F : Type} [Field F] [DecidableEq F] {n t : ℕ} {X : Grid F}
variable {J : Type*} {T : J → ℝ} {s : ℝ}

theorem paid_denote (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (n t : J → ℕ) (X : J → Grid F)
    (p : ∀ i, 0 < n i) (h : Budget T) (l : ∀ i, (t i : ℝ) ≤ T i)
    (w : ∀ i, n i ≤ t i → WideChoice.tariff s (n i) (t i) ≤ T i) :
    Paid F (fun i => ((n i,t i),X i)) (fun i => denote (n i) (t i) (X i)) T := by
  have x := Fixed.var (F:=F) (X:=(ℕ × ℕ) × Grid F)
  apply Paid.test (p:=fun i => n i ≤ t i) h
    ((x.fst.fst.atMost x.fst.snd).paid _ h)
  · let K := {i // n i ≤ t i}
    let g := fun i : K => i.val
    let b := h.pull g
    have c := fun i : K => l (g i)
    have r := WideChoice.eliminate_at P hs (n ∘ g) (t ∘ g) (t ∘ g) (X ∘ g)
      (fun i => p _) (fun _ => le_rfl) (fun i => i.property)
    have u := (x.fst.fst.pair (x.fst.snd.pair x.fst.snd)).pair x.snd
    have a := (u.paid (fun i : K => ((n (g i),t (g i)),X (g i))) b).seq
      (r.mono (U:=T ∘ g) (fun i => w _ i.property))
    have d := (Paid.input (a:=fun i : K => ((n (g i),t (g i)),X (g i))) (F:=F)
      (T:=T ∘ g)).fst
    have m := (d.pair a.fst).seq (paid_slots F _ _ _ b
      (fun i => (Nat.cast_le.mpr i.property).trans (c i)))
    have z := Fixed.var (F:=F) (X:=(ℕ × ℕ) × Mem ℕ)
    have j := Fixed.var (F:=F) (X:=((ℕ × ℕ) × Mem ℕ) × ℕ)
    apply ((d.pair m.snd).seq (z.fst.snd.payTab (.bit false)
      ((j.fst.snd.get j.snd).lt j.fst.fst.fst) _ b c)).congr
    intro i
    rw [denote,ite_eq_left i.property]
    rfl
  · apply ((Fixed.bit true).empty.paid _ (h.pull Subtype.val)).congr
    intro i
    rw [denote,ite_eq_right i.property]

theorem paid_basis (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (n t : J → ℕ) (X : J → Grid F)
    (p : ∀ i, 0 < n i) (h : Budget T) (l : ∀ i, (t i : ℝ) ≤ T i)
    (w : ∀ i, n i ≤ t i → WideChoice.tariff s (n i) (t i) ≤ T i) :
    Paid F (fun i => ((n i,t i),X i)) (fun i => basisIds (n i) (t i) (X i)) T := by
  have a := paid_denote P hs n t X p h l w
  have x := Fixed.var (F:=F) (X:=ℕ × Mem Bool)
  have z := Fixed.var (F:=F) (X:=(ℕ × Mem Bool) × ℕ)
  exact ((Paid.input.fst.snd).pair a).seq
    (x.fst.enumerate (z.fst.snd.get z.snd) _ h l)

end

/-! For a single heavy selector the number of row tokens depends only on the light row prefix and retained row directions. Column-only remnants add no further row tokens. -/
section
open Matrix Finset Skew Skew.Fan Rack Ordinary
namespace Heavy
variable {F : Type} [Field F]
variable {I : Type} {x : Heavy F} {y : Ids × Ids}
  {B : Matrix (Bool ⊕ I) (Bool ⊕ I) F}
  {D : Fan I (Fin x.count) (Fin x.h)} {f : Fin x.p × Bool → I}
  {row : Bool ⊕ I → Bool} {num : Bool ⊕ I → ℕ}

structure Size (x : Heavy F) : Prop where
  pos : 0 < x.c
  width : 0 < x.d
  groups : x.h ≤ x.c+1
  purePairs : x.p ≤ x.d
  shared : x.q ≤ x.c+x.d
  firstRows : ∀ i < x.q, (x.base.shared i).2.1 = true → i < x.c

theorem Size.fits (w : Size x) (y : Ids × Ids)
    {i : ℕ} (u : i < x.nr y) (v : ((x.tiny y).loom.2.2.1 i).2.1 = true) :
    i < x.q ∧ i < x.c ∨ x.q ≤ i ∧ i < x.q+y.1.1 := by
  change (tab (0,false,0) (x.nr y) (fun i => (4+((x.tiny y).shared i).1,
    ((x.tiny y).shared i).2)) i).2.1 = true at v
  rw [tab_in _ _ u] at v
  change (tab (0,false,0) (x.nr y) (x.update y) i).2.1 = true at v
  rw [tab_in _ _ u,update] at v
  by_cases m : i < x.q
  · rw [ite_eq_left m] at v
    exact .inl ⟨m,w.firstRows i m v⟩
  rw [ite_eq_right m] at v
  refine Or.inr ⟨le_of_not_gt m,?_⟩
  by_contra h
  simp [h] at v

theorem Size.tokens (w : Size x) (y : Ids × Ids) :
    (x.tiny y).loom.b ≤ x.c+y.1.1 := by
  let z := (x.tiny y).loom
  let f := fun j => (z.2.2.1 j).2.1
  have l : Lists f (x.nr y) z.ids := enumerate_spec f _
  let idx (i : Fin z.b) := z.ids.2 i.val
  have h (i) : idx i < x.q ∧ idx i < x.c ∨ x.q ≤ idx i ∧ idx i < x.q+y.1.1 :=
    w.fits y (l.valid _ i.isLt).1 (l.valid _ i.isLt).2
  let n (i : Fin z.b) : Fin (x.c+y.1.1) :=
    ⟨if idx i < x.q then idx i else x.c+(idx i-x.q),by have := h i; split <;> omega⟩
  have e : Function.Injective n := by
    intro i j p
    apply Fin.ext
    apply l.inject _ i.isLt _ j.isLt
    change idx i = idx j
    have m := congrArg Fin.val p
    have a := h i
    have b := h j
    dsimp only [n] at m
    split_ifs at m <;> omega
  simpa using Fintype.card_le_of_injective n e

/-! Bounding all auxiliary rows and columns against occupied area. The heavy-by-heavy corner does not enter the area. -/
section

def area (x : Heavy F) := (x.a+x.c+1)*(x.d+1)+(x.b+x.c+1)*(x.c+1)
def spread (x : Heavy F) := x.c+x.d+1

variable [DecidableEq F]

end

end Heavy
end

end NR53.Force
