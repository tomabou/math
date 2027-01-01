import FastLDMI.BranchCosts.Seek
import FastLDMI.Audit.Sites.KeyFinish

/-! One-word labels written only on child rows, with arbitrary prior contents elsewhere. -/

namespace FastLDMI.BranchCosts
open LDMI Arms Arms.Dag Audit.Sites

variable {V K : Type} [DecidableEq V]

structure Cells (V : Type) where
  mask : Finset V
  label : V → ℤ
  owner : ℕ → Option V

def matchesRows (xs : List V) (z : Cells V) (w : TJ.Shield.Pins V) :=
  z.mask = w.mask ∧ z.owner = w.owner ∧ ∀ i ∈ xs, z.label i = column (w.label i)

/-- All three updates from `Coat.register`, with the nonnegative column
written directly into the label cell. -/
def put (z : Cells V) (i : V) (p : ℕ) : Cells V :=
  ⟨insert i z.mask,Function.update z.label i p,Function.update z.owner p (some i)⟩

theorem put_ok {xs : List V} {z : Cells V} {w : TJ.Shield.Pins V}
    (h : matchesRows xs z w) (i : V) (p : ℕ) :
    matchesRows xs (put z i p) (TJ.Coat.register w i p) := by
  refine ⟨by simp only [put,TJ.Coat.register,h.1],by simp only [put,TJ.Coat.register,h.2.1],?_⟩
  intro j a
  by_cases e : j = i
  · subst j
    simp only [put,TJ.Coat.register,Function.update_self,column]
  · simp only [put,TJ.Coat.register,Function.update_of_ne e,h.2.2 j a]

def clear (old : V → ℤ) : List V → Measured (Finset V × (V → ℤ))
  | [] => ⟨(∅,old),steps [.read,.jump]⟩
  | i::l =>
    let x := clear old l
    ⟨(x.result.1.erase i,Function.update x.result.2 i (-1)),
      x.time+steps [.read,.jump,.read,.jump,.read,.write,.write]⟩

theorem clear_ok (old : V → ℤ) (xs : List V) :
    (clear old xs).result.1 = (clearPins xs).result.1 ∧
    (∀ i ∈ xs, (clear old xs).result.2 i = column ((clearPins xs).result.2 i)) ∧
    (clear old xs).time = (clearPins xs).time := by
  induction xs with
  | nil => exact ⟨rfl,fun _ h => False.elim (List.not_mem_nil h),rfl⟩
  | cons i xs ih =>
    rw [clear,clearPins]
    refine ⟨by simp only [ih.1],?_,by simp only [ih.2.2]⟩
    intro j a
    by_cases e : j = i
    · subst j
      simp only [Function.update_self,column]
    · have k := List.mem_of_ne_of_mem e a
      simp only [Function.update_of_ne e,ih.2.1 j k]

variable [Field K] [DecidableEq K]
  (M : Mask V) (bit : V → Bool) (u : V → V) (A : Arms.Site V K)
  (xs : List V) (E : TF.Engine V K)

def assign (z : Cells V) : List V → Measured (Cells V)
  | [] => ⟨z,steps [.read,.jump,.read]⟩
  | i::l =>
    let y := assign z l
    let w := M.ask (u i)
    if bit i ∧ ¬w.result ∧ A.normal i = 0 then
      let k := impulseRows xs E i
      ⟨put y.result i k.result,y.time+k.time+(w.time+steps [
        .read,.jump,.read,.read,.jump,.read,.read,.jump,.read,.read,
        .jump,.read,.read,.jump,.write,.write,.write,.read,.jump,.read])⟩
    else ⟨y.result,y.time+(w.time+steps [
      .read,.jump,.read,.read,.jump,.read,.read,.jump,.read,.read,
      .jump,.read])⟩

theorem assign_ok {z : Cells V} {w : TJ.Shield.Pins V}
    (h : matchesRows xs z w) (l : List V) :
    matchesRows xs (assign M bit u A xs E z l).result (enroll M bit u A xs E w l).result ∧
    (assign M bit u A xs E z l).time = (enroll M bit u A xs E w l).time := by
  induction l with
  | nil => exact ⟨h,rfl⟩
  | cons i l ih =>
    rw [assign,enroll]
    split
    · exact ⟨put_ok ih.1 _ _,by simp only [ih.2]⟩
    exact ⟨ih.1,by simp only [ih.2]⟩

def install (old : V → ℤ) : Measured (Cells V) :=
  let o := clearOwners V E.width
  let p := clear old xs
  let b := o.time + p.time + steps [.write,.write,.write]
  let t := assign M bit u A xs E ⟨p.result.1,p.result.2,o.result⟩ xs
  ⟨t.result,b+t.time+steps [.read,.read,.jump,.read,.jump]⟩

theorem install_ok (old : V → ℤ) :
    matchesRows xs (install M bit u A xs E old).result (installPins M bit u A xs E).result ∧
    (install M bit u A xs E old).time = (installPins M bit u A xs E).time := by
  obtain ⟨g,l,t⟩ := clear_ok old xs
  have b : matchesRows xs
      ⟨(clear old xs).result.1,(clear old xs).result.2,(clearOwners V E.width).result⟩
      (initialise E.width xs).result := ⟨g,rfl,l⟩
  obtain ⟨v,r⟩ := assign_ok M bit u A xs E b xs
  exact ⟨v,by simp only [install,installPins,r,t,initialise]⟩

end FastLDMI.BranchCosts
