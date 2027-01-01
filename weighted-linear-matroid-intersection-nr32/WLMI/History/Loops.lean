import WLMI.History.Valid

/-! # Preservation through iteration, array construction and exceptions -/

noncomputable section
namespace WLMI.History.Valid
open Twin

variable {σ : Type} {P : Policy σ} {s : σ} {v : V} {n : ℕ}

def Cells (P : Policy σ) (s : σ) (v : Fin n → V) : Prop :=
  ∀ i, P.Good s (v i)

def PairOK (P : Policy σ) (s : σ) (v : V × V) := P.Good s v.1 ∧ P.Good s v.2

def Choice (P : Policy σ) (s : σ) : V ⊕ V → Prop
  | .inl v | .inr v => P.Good s v

theorem fill {f : Fin n → Journal V}
    (hf : ∀ {t m}, P.Ext s m t → ∀ i, Valid P P.Good t (f i)) :
    Valid P (Cells P) s (Journal.fill n f) := by
  induction n generalizing s with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    rw [Journal.fill]
    apply pay
    apply bind (hf (P.refl s) 0)
    intro t m x he hx
    apply bind (ih (s := t) (f := fun i => f i.succ) (fun hv i => hf (P.trans he hv) i.succ))
    intro u k y hu hy
    rw [Valid]
    intro i
    cases i using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using P.mono hu hx
    | succ i => simpa only [Fin.cons_succ] using hy i

theorem stream {f : V → Journal (V × V)} (n : ℕ) (hv : P.Good s v)
    (hf : ∀ {t m x}, P.Ext s m t → P.Good t x → Valid P (PairOK P) t (f x)) :
    Valid P (Cells P) s (Journal.stream f n v) := by
  induction n generalizing s v with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    rw [Journal.stream]
    apply pay
    apply bind (hf (P.refl s) hv)
    intro t m x he hx
    apply bind (ih hx.2 (fun hu => hf (P.trans he hu)))
    intro u k y hu hy
    rw [Valid]
    intro i
    cases i using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using P.mono hu hx.1
    | succ i => simpa only [Fin.cons_succ] using hy i

theorem countdown {f : Fin n → V → Journal V} (m : ℕ) (h : m ≤ n) (hv : P.Good s v)
    (hf : ∀ {t k x}, P.Ext s k t → P.Good t x → ∀ i, Valid P P.Good t (f i x)) :
    Valid P P.Good s (Journal.countdown f m h v) := by
  induction m generalizing s v with
  | zero => exact hv
  | succ m ih =>
    rw [Journal.countdown]
    apply pay
    apply bind (hf (P.refl s) hv ⟨m,h⟩)
    intro t k x he hx
    exact ih _ hx (fun hu => hf (P.trans he hu))

theorem unwind {f : V → List V → V → Journal V} {l : List V}
    (hl : ∀ x ∈ l, P.Good s x) (hv : P.Good s v)
    (hf : ∀ {t k x y ys}, P.Ext s k t → P.Good t x → P.Good t y →
      (∀ z ∈ ys, P.Good t z) → Valid P P.Good t (f y ys x)) :
    Valid P P.Good s (Journal.unwind f l v) := by
  induction l generalizing s v with
  | nil => exact hv
  | cons a l ih =>
    rw [Journal.unwind]
    apply pay
    have htail : ∀ x ∈ l, P.Good s x := fun x h => hl x (List.mem_cons_of_mem _ h)
    apply bind (hf (P.refl s) hv (hl a (List.mem_cons_self ..)) htail)
    intro t k x he hx
    exact ih (fun y h => P.mono he (htail y h)) hx (fun hu => hf (P.trans he hu))

theorem repeatLog {f : V → Journal (V ⊕ V)} (n : ℕ) (hv : P.Good s v)
    (hf : ∀ {t m x}, P.Ext s m t → P.Good t x → Valid P (Choice P) t (f x)) :
    Valid P (Optional P.Good) s (Journal.repeatLog f n v) := by
  induction n generalizing s v with
  | zero => exact True.intro
  | succ n ih =>
    rw [Journal.repeatLog]
    apply pay
    apply bind (hf (P.refl s) hv)
    intro t k x he hx
    cases x with
    | inl y => exact ih (v := y) hx (fun hu => hf (P.trans he hu))
    | inr y => exact hx

theorem ofOption {y : Option V} (h : Optional P.Good s y) :
    P.Good s (Value.ofOption y) := by
  cases y with
  | none => exact P.empty
  | some y => exact P.full h

end WLMI.History.Valid
