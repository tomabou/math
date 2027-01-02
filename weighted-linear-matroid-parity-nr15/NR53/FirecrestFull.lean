import NR53.ForceArea
import NR53.FirecrestOwners

/-! The complete page can go through the shortest-path search without compressing the heavy directions. Count actual row tokens, including the heavy row strip. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Force.Heavy
open Matrix Finset Skew Skew.Fan Rack Ordinary Panel
variable {F I : Type} [Field F] [DecidableEq F]
  {x : Heavy F} {B : Matrix (Bool ⊕ I) (Bool ⊕ I) F}
  {d₀ : Fan I (Fin x.count) (Fin x.h)} {f : Fin x.p × Bool → I}
  {row : Bool ⊕ I → Bool} {num : Bool ⊕ I → ℕ}
  {J : Type*}

def fullRows (x : Heavy F) := x.c+x.a+1
def fullWidth (x : Heavy F) := x.fullRows+x.d+x.b

structure FullSize (x : Heavy F) : Prop extends Size x where
  strip : ∀ i : Fin x.b, (x.base.shared (x.q+x.a+i.val)).2.1 = false

theorem FullSize.tokens (w : FullSize x) : x.base.loom.b ≤ x.c+x.a := by
  let z := x.base.loom
  let q := fun j => (z.2.2.1 j).2.1
  have u : Lists q x.count z.ids := enumerate_spec q _
  let i (j : Fin z.b) := z.ids.2 j.val
  have t (j) : i j < x.q ∧ i j < x.c ∨ x.q ≤ i j ∧ i j < x.q+x.a := by
    have a : i j < x.q+x.a+x.b := (u.valid _ j.isLt).1
    have v := (u.valid _ j.isLt).2
    change (tab (0,false,0) x.count x.base.share (i j)).2.1 = true at v
    rw [tab_in _ _ (u.valid _ j.isLt).1] at v
    change (x.base.shared (i j)).2.1 = true at v
    by_cases d : i j < x.q
    · exact .inl ⟨d,w.firstRows _ d v⟩
    refine .inr ⟨by omega,?_⟩
    by_contra! e
    have k := w.strip ⟨i j-(x.q+x.a),by omega⟩
    rw [show x.q+x.a+(⟨i j-(x.q+x.a),by omega⟩ : Fin x.b).val = i j by
      dsimp; omega,v] at k
    contradiction
  let r (j : Fin z.b) : Fin (x.c+x.a) :=
    ⟨if i j < x.q then i j else x.c+(i j-x.q),by have := t j; split <;> omega⟩
  have e : Function.Injective r := by
    intro j k l
    apply Fin.ext
    apply u.inject _ j.isLt _ k.isLt
    change i j = i k
    have a := t j
    have b := t k
    have v := congrArg Fin.val l
    dsimp only [r] at v
    split_ifs at v <;> omega
  simpa using Fintype.card_le_of_injective r e

/-! The full two-terminal search at a node costs its rectangular area times one logarithm. -/
def fullRate (x : Heavy F) := 81*(x.fullRows*x.fullWidth)*logFactor (64*x.fullWidth)

theorem FullSize.charge (w : FullSize x) : x.base.fee ≤ (x.fullRate:ℝ) := by
  let a := x.base.loom.baseInput
  have r : x.base.r+4 ≤ 4*x.fullRows := by change x.c+x.a+4 ≤ 4*(x.c+x.a+1); omega
  have t : x.base.t+4 ≤ 4*x.fullWidth := by
    change x.d+x.b+4 ≤ 4*(x.c+x.a+1+x.d+x.b)
    omega
  have u : a.rows+1 ≤ 5*x.fullRows := by
    have := w.tokens
    have := w.groups
    change 2*(x.base.loom.b+x.h)+2+1 ≤ 5*(x.c+x.a+1)
    omega
  have v : a.pairs ≤ 4*x.fullWidth := by
    have := w.tokens
    have := w.groups
    have := w.shared
    have := w.purePairs
    change x.base.loom.b+(x.h+(x.q+x.a+x.b+(x.p+2))) ≤ 4*(x.c+x.a+1+x.d+x.b)
    omega
  have h : x.fullRows ≤ x.fullWidth := by unfold fullWidth; omega
  have p : 0 < x.fullRows := Nat.succ_pos _
  have s : spanSize a+1 ≤ 13*x.fullWidth := by unfold spanSize; omega
  have m : HI.levels a ≤ logFactor (64*x.fullWidth) := by
    apply logFactor_mono
    unfold HI.span HI.room
    omega
  have q : (x.base.r+4)*(x.base.t+4)+HI.prepTime a ≤ x.fullRate := by
    refine (Nat.add_le_add (Nat.mul_le_mul r t) (Nat.mul_le_mul (Nat.mul_le_mul u s) m)).trans ?_
    unfold fullRate
    nlinarith [Nat.le_mul_of_pos_right (x.fullRows*x.fullWidth) (logFactor_pos (64*x.fullWidth))]
  unfold Panel.fee HI.runTime
  exact_mod_cast q

/-! One deterministic execution and its least-support theorem. No price or support certificate is supplied to the routine. -/
theorem fixed_base : Fixed F (base (F:=F)) := by
  have a := Fixed.var (F:=F) (X:=Heavy F)
  have u := a.snd.snd.fst
  have c := ((u.fst.inc a.fst.fst).inc a.fst.snd).pair u.snd
  have z := (a.snd.fst.fst.inc a.fst.fst).pair (a.snd.fst.snd.inc a.fst.snd)
  exact c.pair (z.pair a.snd.snd.snd)

theorem fullPaid (x : J → Heavy F) (h : ∀ j, FullSize (x j)) :
    Paid F x (fun j => (x j).base.answer) (fun j => ((x j).fullRate:ℝ)) :=
  ((fixed_base.paid x (Panel.baseline (base ∘ x))).seq
    (Panel.paid_answer F (base ∘ x))).mono (fun j => (h j).charge)

end NR53.Force.Heavy
