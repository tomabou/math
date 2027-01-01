import WLMI.PivotBits.Affine
import WLMI.Delay.DelayNext

/-!
# Height of the actual two-level delayed dictionary

The rank-one correction to a checkpoint factors into two long vectors.
Expanding it naively at every insertion would multiply two previous height
budgets. Instead one of the vectors is a column or row of the current
dictionary. This gives an affine update even when pivot rows repeat.
-/
noncomputable section
namespace WLMI.PivotBits.Near
open WLMI.Delay Matrix Function WLMI.Gauss WLMI.Height
variable {K : Type} [Field K] {r n k l s t : ℕ}
    {z : Box K r n k l} {u : Fin k} {v : Fin l} {A : Mat K r n}

/-- The two logical accumulators after installing one inner correction. -/
theorem amended (h : Delay.Ready z s t A) (hv : v.val = t) (a b : Vec K k) :
    (amend z v a b).P = z.P + vecMulVec (z.U.mulVec a) b ∧
    (amend z v a b).Q = z.Q + vecMulVec a (vecMul b z.V) := by
  let y := amend z v a b
  have eq : y.L * y.W = z.L*z.W + vecMulVec a b := by
    have hc := mul_change (U:=z.L) (V:=z.W) (U':=y.L) (V':=y.W) (u:=v)
      (fun _ _ h => updateCol_ne h) (fun _ j h => congrFun (updateRow_ne h) j)
      (Or.inl (h.clean v hv.ge).1)
    have h₁ : y.L.col v = a := by ext; exact Matrix.updateCol_self
    have h₂ : y.W.row v = b := Matrix.updateRow_self
    rw [h₁,h₂] at hc
    exact hc
  constructor
  · change z.P₀ + z.U * (y.L * y.W) = _
    rw [eq,Matrix.mul_add,← add_assoc,mul_vecMulVec]; rfl
  · change z.Q₀ + (y.L * y.W) * z.V = _
    rw [eq,Matrix.add_mul,← add_assoc,vecMulVec_mul]; rfl

variable [DecidableEq K] {i : Fin r} {e : Fin n}

/-- Expanded affine updates for the very boxes used in Delay.push. -/
theorem logical (h : Delay.Ready z s t A) (hu : u.val = s) (hv : v.val = t)
    (i : Fin r) (e : Fin n) :
    let a := coefficient (A i e)
    let b := Delay.diagonal (A i e)
    let w := Delay.push z u v i e
    (∀ j f, w.P j f = z.P j f +
        (a * A j e + if j = i then b else 0) * beta (z.P.row i) u f) ∧
    (∀ j f, w.Q j f = z.Q j f + alpha (z.Q.col e) u a j * A i f) := by
  let a := coefficient (A i e)
  let b := Delay.diagonal (A i e)
  let y := enlarge z u (i,e,a,b)
  obtain ⟨hp,hq,hy⟩ := extension h hu.ge (i,e,a,b)
  obtain ⟨p,q⟩ := amended hy hv (alpha (z.Q.col e) u a) (beta (z.P.row i) u)
  have row (f : Fin n) : vecMul (beta (z.P.row i) u) y.V f = A i f := by
    rw [beta_mul]
    have hh := congrArg (fun M : Mat K r n => M i f) hy.left
    change z.A i f + (y.P*y.V) i f = _ at hh
    rw [show y.P = z.P from hp] at hh
    have h₀ : y.V u f = z.A i f := by simp [y,enlarge,Box.V,Box.A,Box.items,rightEntry]
    rw [h₀,add_comm]; exact hh
  have col (j : Fin r) : y.U.mulVec (alpha (z.Q.col e) u a) j =
      a * A j e + if j = i then b else 0 := by
    rw [mul_alpha]
    have hh := congrArg (fun M : Mat K r n => M j e) hy.right
    change z.A j e + (y.U*y.Q) j e = _ at hh
    rw [show y.Q = z.Q from hq] at hh
    have h₀ : y.U j u = a * z.A j e + if j = i then b else 0 := by
      simp [y,enlarge,Box.U,Box.A,Box.items,leftEntry]
    rw [h₀,← hh,mul_add,add_assoc,add_left_comm]
    rfl
  have ho : z.out = A := h.left
  dsimp only [Delay.push,attach]
  rw [ho,p,q,hp,hq]
  constructor
  · intro j f
    rw [Matrix.add_apply,vecMulVec_apply]
    rw [show (enlarge z u (i,e,coefficient (A i e),Delay.diagonal (A i e))).U.mulVec
      (alpha (z.Q.col e) u (coefficient (A i e))) j = _ from col j]
  · intro j f
    rw [Matrix.add_apply,vecMulVec_apply]
    rw [show vecMul (beta (z.P.row i) u)
      (enlarge z u (i,e,coefficient (A i e),Delay.diagonal (A i e))).V f = _ from row f]

/-- Actual field-valued slots, augmented by their logical values. -/
inductive Stored (z : Box K r n k l) : K → Prop
  | p (j h) : Stored z (z.P j h)
  | q (j h) : Stored z (z.Q j h)
  | base (j h) : Stored z (z.A j h)
  | p₀ (j h) : Stored z (z.P₀ j h)
  | q₀ (j h) : Stored z (z.Q₀ j h)
  | l (j h) : Stored z (z.L j h)
  | w (j h) : Stored z (z.W j h)
  | a (j i e x y) (h : z.items j = some (i,e,x,y)) : Stored z x
  | b (j i e x y) (h : z.items j = some (i,e,x,y)) : Stored z y

theorem push_gate (h : Delay.Ready z s t A) (hu : u.val = s) (hv : v.val = t)
    (i : Fin r) (e : Fin n) :
    ∀ x, Stored (Delay.push z u v i e) x → Gate (Stored z) (PivotCoeffs A i e) 5 x := by
  let C := PivotCoeffs A i e
  let S := Stored z
  let a := coefficient (A i e)
  let b := Delay.diagonal (A i e)
  have hi : C (A i e)⁻¹ := .inr rfl
  have hc (j f) : C (A j f) := .inl ⟨j,f,rfl⟩
  have ha {x : K} {m : ℕ} (hx : Gate S C m x) : Gate S C (m+1) (a*x) := by
    rw [show a = -(A i e)⁻¹ by simp [a,coefficient],neg_mul]
    exact (hx.mul hi).neg
  have hb {x : K} {m : ℕ} (hx : Gate S C m x) : Gate S C (m+1) (b*x) := by
    dsimp only [b,Delay.diagonal]
    split
    · rw [zero_sub,neg_one_mul]
      exact hx.neg.pad
    · exact hx.mul hi
  have ha' : Gate S C 1 a := by simpa using ha Gate.one
  have hb' : Gate S C 1 b := by simpa using hb Gate.one
  have hal (j : Fin k) : Gate S C 2 (alpha (z.Q.col e) u a j) := by
    exact (ha (.read (.q j e))).add (Gate.indicator (j = u)).pad
  have hbe (f : Fin k) : Gate S C 1 (beta (z.P.row i) u f) :=
    (Gate.read (.p i f)).add (Gate.indicator (f = u))
  have ho : z.out = A := h.left
  obtain ⟨hp,hq⟩ := logical h hu hv i e
  intro x hx
  cases hx with
  | p j f =>
    rw [hp]
    rw [add_mul, mul_assoc]
    apply Gate.add ((Gate.read (.p j f)).mono (by decide))
    apply Gate.add (ha ((hbe f).mul (hc j e)))
    split
    · exact (hb (hbe f)).pad
    · rw [zero_mul]; exact Gate.zero.mono (by decide)
  | q j f =>
    rw [hq,mul_comm (alpha ..)]
    exact ((Gate.read (.q j f)).mono (by decide)).add
      (((hal j).mul (hc i f)).mono (by decide))
  | base j f => exact (Gate.read (.base j f)).mono (by decide)
  | p₀ j f => exact (Gate.read (.p₀ j f)).mono (by decide)
  | q₀ j f => exact (Gate.read (.q₀ j f)).mono (by decide)
  | l j f =>
    change Gate S C 5 (z.L.updateCol v (alpha (z.Q.col e) u (coefficient (z.out i e))) j f)
    rw [ho]
    by_cases hfv : f = v
    · subst f; rw [Matrix.updateCol_self]; exact (hal j).mono (by decide)
    · rw [Matrix.updateCol_ne hfv]; exact (Gate.read (.l j f)).mono (by decide)
  | w j f =>
    change Gate S C 5 (z.W.updateRow v (beta (z.P.row i) u) j f)
    by_cases hjv : j = v
    · subst j; rw [Matrix.updateRow_self]; exact (hbe f).mono (by decide)
    · rw [Matrix.updateRow_ne hjv]; exact (Gate.read (.w j f)).mono (by decide)
  | a j i' e' x y hx =>
    change Function.update z.items u (some (i,e,coefficient (z.out i e),Delay.diagonal (z.out i e))) j =
      some (i',e',x,y) at hx
    by_cases hju : j = u
    · subst j; rw [ho,Function.update_self] at hx
      cases hx; exact ha'.mono (by decide)
    · rw [Function.update_of_ne hju] at hx
      exact (Gate.read (.a j i' e' x y hx)).mono (by decide)
  | b j i' e' y _ hx =>
    change Function.update z.items u (some (i,e,coefficient (z.out i e),Delay.diagonal (z.out i e))) j =
      some (i',e',y,x) at hx
    by_cases hju : j = u
    · subst j; rw [ho,Function.update_self] at hx
      cases hx; exact hb'.mono (by decide)
    · rw [Function.update_of_ne hju] at hx
      exact (Gate.read (.b j i' e' y x hx)).mono (by decide)

variable {g : Gauge K} {a b : ℕ}

omit [DecidableEq K] in
theorem fresh_bound (ha : Table g A b) : Joint g (Stored (fresh k l A)) b := by
  obtain ⟨d,hd,hd',h⟩ := ha
  refine ⟨d,hd,hd',?_⟩
  intro x hx
  cases hx with
  | base i j => exact h i j
  | p i j | q i j | p₀ i j | q₀ i j | l i j | w i j =>
    simp [fresh,Box.P,Box.Q,Box.L,Box.W,Box.P₀,Box.Q₀]
    exact g.zero _
  | a _ _ _ _ _ h | b _ _ _ _ _ h => cases h

omit [DecidableEq K] in
theorem save_bound (hs : Joint g (Stored z) b) : Joint g (Stored (Delay.save z)) b := by
  obtain ⟨d,hd,hd',h⟩ := hs
  refine ⟨d,hd,hd',?_⟩
  intro x hx
  cases hx with
  | base i j => exact h _ (.base i j)
  | p i j =>
    have he : (Delay.save z).P = z.P := by simp [Box.P,Box.P₀,Box.L,Delay.save]
    rw [he]; exact h _ (.p i j)
  | q i j =>
    have he : (Delay.save z).Q = z.Q := by simp [Box.Q,Box.Q₀,Box.L,Delay.save]
    rw [he]; exact h _ (.q i j)
  | p₀ i j => exact h _ (.p i j)
  | q₀ i j => exact h _ (.q i j)
  | l i j | w i j => change g.short b (d*0); rw [mul_zero]; exact g.zero _
  | a j i e x y he => exact h _ (.a j i e x y he)
  | b j i e y _ he => exact h _ (.b j i e y x he)

theorem push_bound (hz : Joint g (Stored z) b) (ha : Table g A a)
    (h : Delay.Ready z s t A) (hu : u.val = s) (hv : v.val = t) (i : Fin r) (e : Fin n) :
    Joint g (Stored (Delay.push z u v i e)) (b+5*(a+a+g.loss+g.loss+1)) :=
  hz.advance (pivotCoeffs ha i e) (push_gate h hu hv i e)

def rate (g : Gauge K) (a : ℕ) := 5*(a+a+g.loss+g.loss+1)

theorem step_bound {z : Store K r n k l} (hz : Joint g (Stored z.1) b)
    (h : Active z A) (i : Fin r) (e : Fin n)
    (ha : Table g A a) (ht : Table g (turn A i e) a) :
    Joint g (Stored (Delay.next z i e).1) (b+rate g a) := by
  have hp := push_bound hz ha h (u:=z.2.1) (v:=z.2.2) rfl rfl i e
  unfold Delay.next
  dsimp only
  split
  · have he := (push_ok (u:=z.2.1) (v:=z.2.2) h rfl rfl i e).left
    change Joint g (Stored (fresh k l (Delay.push z.1 z.2.1 z.2.2 i e).out)) _
    rw [Box.out,he]
    exact (fresh_bound ht).mono (by unfold rate; omega)
  split
  · exact save_bound hp
  · exact hp

/-- Run the same bounded store transitions on arbitrary indices. -/
def simulate (z : Store K r n k l) (xs : List (Fin r × Fin n)) :=
  xs.foldl (fun y p => Delay.next y p.1 p.2) z

theorem history {z : Store K r n k l} {D : Mat K r n}
    (hd : Table g D a) (ht : Trace D A) (h : Active z A)
    (hz : Joint g (Stored z.1) b) (xs : List (Fin r × Fin n)) :
    Joint g (Stored (simulate z xs).1) (b+xs.length * rate g (budget g r a)) := by
  induction xs generalizing A z b with
  | nil => simpa [simulate]
  | cons p xs ih =>
    have he := ht.total p.1 p.2
    have hy := ht.bound hd
    have hx := he.bound hd
    rw [Fintype.card_fin] at hy hx
    have hn := step_bound hz h p.1 p.2 hy hx
    have hh := ih he (h.next p.1 p.2) hn
    rw [List.length_cons, Nat.succ_mul, add_comm (xs.length * _), ← add_assoc]
    exact hh

/-- Includes arbitrary failed histories and any number of saves or flushes. -/
theorem run (hk : 0 < k) (hl : 0 < l) (ha : Table g A b)
    (xs : List (Fin r × Fin n)) :
    Joint g (Stored (simulate (Delay.start hk hl A) xs).1)
      (b+xs.length * rate g (budget g r b)) :=
  history ha .start (start_active hk hl A) (fresh_bound ha) xs

end WLMI.PivotBits.Near
