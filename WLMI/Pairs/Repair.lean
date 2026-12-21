import WLMI.Pairs.Bonds
import WLMI.Distances.DampCost

/-!
# Extending a price certificate from a quotient

Subtract a multiple of the order to obtain ordinary dominance, lift it,
then add back that order. The values on the two colors of an exterior
pair agree in both lifts, even when the two lifts use different pivots.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Flag
open Finset Function Matrix LV
variable {K ι κ : Type} [Field K] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]
  {P Q R : Rule ι} {p q u z : Paint ι} {w : ι → ℝ}
  {a b : Choice ι} {E M D C L U B : ℝ}

def combineZ (t p d : Paint ι) (C : ℝ) : Paint ι :=
  fun e => t e + C*p e + d e

theorem recombine {t d : Paint ι}
    (h : Filter P Q p) (ha : Q (pick a)) (hp : Steps p D)
    (hdom : Dom P (pick a) t) (hc : 0 ≤ C) (hd : ∀ e, L ≤ d e ∧ d e ≤ U) :
    Bonds P Q a (combineZ t p d C) (U-L) (C-(U-L)) := by
  constructor
  · intro i e he
    have h₁ := hdom i e he
    have h₂ := mul_le_mul_of_nonneg_left (h.dom ha _ _ he) hc
    unfold slack combineZ
    linarith [(hd e).2,(hd (pick a i)).1]
  · intro i e he hn
    have ht : p e < p (pick a i) := lt_of_le_of_ne (h.dom ha _ _ he)
      (fun h' => hn ((h.arc ha i e).mpr ⟨he,h'⟩))
    have h₂ := mul_le_mul_of_nonneg_left (hp.sep _ _ ht) hc
    unfold slack combineZ
    linarith [hdom i e he,(hd e).2,(hd (pick a i)).1]

def offset (p z : Paint ι) (C : ℝ) := top (fun _ => True) (fun e => C*p e - z e)

theorem polished (p z : Paint ι) (a : Choice ι) (C : ℝ) (he : 0 ≤ E) (e) :
    0 ≤ polish p z a C E (offset p z C) e := by
  have hb : C*p e - z e ≤ offset p z C :=
    below_top (H:=fun _ => True) (e:=e) trivial (fun i => C*p i - z i)
  unfold polish
  split <;> linarith

def patch (a : Choice ι) (w : κ → ℝ) (E : ℝ) : Paint (ι ⊕ κ) :=
  fun e => Sum.elim (fun i => if a i = e.2 then -E else 0)
    (fun j => if e.2 then w j else 0) e.1

theorem patch_bound {w : κ → ℝ} (he : 0 ≤ E) (hl : 0 ≤ L) (hw : ∀ j, |w j| ≤ L)
    (e : Color (ι ⊕ κ)) : -E-L ≤ patch a w E e ∧ patch a w E e ≤ L := by
  obtain ⟨i,b⟩ := e
  cases i with
  | inl i =>
    change -E-L ≤ (if a i = b then -E else 0) ∧ _ ≤ L
    simp only [patch,Sum.elim_inl]
    split <;> constructor <;> linarith
  | inr j =>
    have hv := abs_le.mp (hw j)
    simp only [patch,Sum.elim_inr]
    split <;> constructor <;> linarith

def restore (p z : Paint ι) (a : Choice ι) (C E B : ℝ)
    (t l w : κ → ℝ) := combineZ (spread (polish p z a C E B) t) (spread p l) (patch a w E) C

theorem restore_diff (p z : Paint ι) (a : Choice ι) (C E B : ℝ)
    (t l : κ → ℝ) {w : ι ⊕ κ → ℝ} (hw : diff z = w ∘ Sum.inl) :
    diff (restore p z a C E B t l (w ∘ Sum.inr)) = w := by
  funext i
  cases i with
  | inl i =>
    have hi : z (i,true) - z (i,false) = w (.inl i) := congrFun hw i
    cases ha : a i <;>
      simp [diff,restore,combineZ,spread,polish,patch,ha] <;> linarith
  | inr j =>
    simp [diff,restore,combineZ,spread,patch]

variable {A : Rep K (ι ⊕ κ)} {X : Rule (ι ⊕ κ)} {x : κ → K}
  {r : Choice (ι ⊕ κ)} {l : κ → ℝ} {w' : ι ⊕ κ → ℝ}

def refill (A : Rep K (ι ⊕ κ)) (p z : Paint ι) (a : Choice ι) (C E : ℝ) :=
  levels (law A) (pick a) (polish p z a C E (offset p z C))

theorem restore_ok
    (h : Protect (project (law A)) P (pick (left r)))
    (hX : Filter (law A) X (spread p l)) (hr : X (pick r))
    (hs : Steps (spread p l) D) (hu : Steps p D)
    (k : Filter P Q p) (ha : Q (pick (left r)))
    (hz : Bonds P Q (left r) z E M) (hm : C*D ≤ M)
    (hx : Reliable A (pick (left r)) x)
    (hc : 0 ≤ C) (he : 0 ≤ E) (hl : 0 ≤ L) (hw : ∀ j, |w' (.inr j)| ≤ L) :
    Bonds (law A) X r (restore p z (left r) C E (offset p z C)
      (refill A p z (left r) C E) l (w' ∘ Sum.inr)) (E+2*L) (C-(E+2*L)) := by
  have unique : UniqueCols P := fun _ hf => unique_project (unique_law A) (h.sub hf)
  let t := polish p z (left r) C E (offset p z C)
  have h₁ : Dom (project (law A)) (pick (left r)) t :=
    h.dom (hz.polish_dom unique k ha hu hc hm he _)
  have ha' : join (pick (left r)) (right r) = pick r := by rw [← pick_cat,cat_eq]
  have h₂ : Dom (law A) (pick r) (spread t (refill A p z (left r) C E)) := by
    have hh := hx.dom_completion h₁ (polished p z (left r) C he)
      (c:=right r) (by rw [ha']; exact hX.old hr)
    rw [ha'] at hh
    exact hh
  have hb := recombine hX hr hs h₂ hc
    (patch_bound (a:=left r) (w:=w' ∘ Sum.inr) he hl hw)
  rw [show L - (-E - L) = E + 2*L by ring] at hb
  exact hb

end WLMI.Flag
end

/-!
# One step of the backwards computation

The distance labels are measured relative to the already certified prices
on the smaller face. All edge lengths used by the search are nonnegative.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Flag
open Finset Function
variable {n : ℕ} {P Q R : Rule (Fin n)} {a : Choice (Fin n)}
  {p z v : Paint (Fin n)} {E M H B : ℝ}

abbrev Adj (n : ℕ) := Fin n → Fin n → Bool
def alt (a : Choice (Fin n)) (j : Fin n) : Color (Fin n) := (j,!a j)

def Goal (a : Choice (Fin n)) (p : Paint (Fin n)) (E M : ℝ)
    (i : Fin n) (e : Color (Fin n)) :=
  if p e = p (pick a i) then -E else M

def length (a : Choice (Fin n)) (v p : Paint (Fin n)) (E M : ℝ) (G : Adj n) :
    Damp.Graph n :=
  fun i j => if G i j then some (slack a v i (alt a j) - Goal a p E M i (alt a j)) else none

def seed (a : Choice (Fin n)) (z v : Paint (Fin n)) : Wt n :=
  fun i => z (pick a i) - v (pick a i)

def adjustZ (v : Paint (Fin n)) (d : Wt n) : Paint (Fin n) := fun e => v e + d e.1
def repair (a : Choice (Fin n)) (z v p : Paint (Fin n)) (E M : ℝ) (G : Adj n) :=
  adjustZ v (Damp.limit (length a v p E M G) (seed a z v))

theorem adjustZ_diff (v : Paint (Fin n)) (d : Wt n) : diff (adjustZ v d) = diff v := by
  funext i; unfold diff adjustZ; ring

theorem adjustZ_slack (a : Choice (Fin n)) (v : Paint (Fin n)) (d : Wt n)
    (i : Fin n) (e : Color (Fin n)) :
    slack a (adjustZ v d) i e = slack a v i e + d i - d e.1 := by
  simp only [slack,adjustZ,pick]
  ring

theorem adjustZ_seed (hd : diff z = diff v) : adjustZ v (seed a z v) = z := by
  funext e
  obtain ⟨i,b⟩ := e
  have he := congrFun hd i
  unfold diff at he
  cases h : a i <;> cases b <;> simp [adjustZ,seed,pick,h] <;> linarith

theorem slack_seed (hd : diff z = diff v) (i : Fin n) (e : Color (Fin n)) :
    slack a z i e = slack a v i e + seed a z v i - seed a z v e.1 := by
  rw [← adjustZ_slack,adjustZ_seed hd]

theorem Bonds.target (h : Bonds Q R a v E M) (hf : Filter Q R p) (ha : R (pick a))
    (i e) (he : Arc Q a i e) : Goal a p E M i e ≤ slack a v i e := by
  unfold Goal
  split
  · exact h.all i e he
  · rename_i hn
    exact h.gap i e he (fun h' => hn ((hf.arc ha i e).mp h').2)

variable {G : Adj n}

def Displays (Q : Rule (Fin n)) (a : Choice (Fin n)) (G : Adj n) :=
  ∀ i j, G i j = true ↔ Arc Q a i (alt a j)

theorem FitsLength (h : Bonds P Q a z H B) (hv : Bonds Q R a v E M)
    (hs : ∀ ⦃f⦄, Q f → P f) (hf : Filter Q R p) (ha : R (pick a))
    (hd : diff z = diff v) (he : 0 ≤ E) (hm : 0 ≤ M) (hh : 0 ≤ H)
    (hg : Displays Q a G) :
    Damp.Fits (length a v p E M G) (seed a z v) (H+M) := by
  refine ⟨by linarith,?_,?_⟩
  · intro i j w hw
    unfold length at hw
    split at hw
    case isFalse => contradiction
    rename_i hx
    obtain rfl := Option.some.inj hw
    exact sub_nonneg.mpr (hv.target hf ha _ _ ((hg _ _).mp hx))
  · intro i j w hw
    unfold length at hw
    split at hw
    case isFalse => contradiction
    rename_i hx
    obtain rfl := Option.some.inj hw
    have hl := h.all i (alt a j) (hs ((hg _ _).mp hx))
    rw [slack_seed hd] at hl
    have h₀ : (alt a j).1 = j := rfl
    rw [h₀] at hl
    unfold Goal
    split <;> linarith

theorem repair_labels (h : Bonds P Q a z H B)
    (hu : UniqueCols Q) (hf : Filter Q R p) (ha : R (pick a))
    (hd : diff z = diff v) (he : 0 ≤ E) (hm : 0 ≤ M)
    (hb : M + n * (H+M) ≤ B) (hg : Displays Q a G) {d : Wt n}
    (hk : Damp.Done (length a v p E M G) (seed a z v) (H+M) d) :
    Bonds P R a (adjustZ v d) E M := by
  have h₁ (i e) (hx : Arc Q a i e) :
      Goal a p E M i e ≤ slack a (adjustZ v d) i e := by
    obtain ⟨j,b⟩ := e
    by_cases h' : b = a j
    · subst b
      have hi : i = j := by
        by_contra hn
        apply hn
        apply hu hx
        rw [update_self,update_of_ne (Ne.symm hn)]; rfl
      subst j
      simpa [Goal,slack,pick] using he
    · have heq : (j,b) = alt a j := Prod.ext rfl (by
        cases ha' : a j <;> simp [ha'] at h' <;> simp [h',alt,ha'])
      rw [heq] at hx ⊢
      have hj := hk.good i j (slack a v i (alt a j) - Goal a p E M i (alt a j))
        (by simp [length,(hg i j).mpr hx])
      rw [adjustZ_slack]
      change _ ≤ _ + _ - d j
      linarith
  have h₂ (i e) (hx : Arc P a i e) (hn : ¬ Arc Q a i e) :
      M ≤ slack a (adjustZ v d) i e := by
    have hl := h.gap i e hx hn
    rw [slack_seed hd] at hl
    rw [adjustZ_slack]
    linarith [hk.lower i,hk.upper e.1]
  constructor
  · intro i e hx
    by_cases hy : Arc Q a i e
    · refine le_trans ?_ (h₁ i e hy)
      unfold Goal
      split <;> linarith
    · exact le_trans (by linarith) (h₂ i e hx hy)
  · intro i e hx hn
    by_cases hy : Arc Q a i e
    · have hn' : p e ≠ p (pick a i) := fun h' => hn ((hf.arc ha i e).mpr ⟨hy,h'⟩)
      have := h₁ i e hy
      rwa [Goal,ite_eq_right hn'] at this
    · exact h₂ i e hx hy

end WLMI.Flag
end
