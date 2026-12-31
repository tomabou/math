import Rank2.Large.Potential

/-! Each successful displacement increases the bounded progress measure. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.Large.Batch
open Matrix Finset Module Run Code Scheme Polynomial Transfer Pencil

variable {d m n p r G b h : ℕ} {I J K : Type} [Field K] [DecidableEq K]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {R Z : ℕ[X]} {g : Gauge K} {z : Fin d → K} {t : Fin m → K}
  {D : Instance m I J K} {S W : Finset (Fin m)}
  {L : Matrix I (Line m) K} {u : Resources d m r G R Z} {a : Named m r}
  {v₀ : Data n p m K} {s : Support m} {P : Matrix (Fin p) (Fin n) K}


open Compress Assemble
variable {x t' : Fin m → K} {E : Matrix a.F I K} {e : ℕ}

def transported (D : Instance m I J K) (x : Fin m → K) :=
  moveL D.C (D.movement x) D.L

def gained (D : Instance m I J K) (x : Fin m → K) (r : ℕ) :=
  regular D.C (scales x) ∧ r^2432 ≤ (D.value x).rank

structure Benefit (D : Instance m I J K) (a : Named m r) (E : Matrix a.F I K)
    (S : Finset (Fin m)) (x : Fin m → K) : Prop where
  within : Within a.W x
  regular : Transfer.regular D.C (scales x)
  tables : ∀ i < colours (r^8), Pack (cols (transported D x)) (coords S) (bundle a.data.table i)
  groups : ∀ i, Pack (cols (transported D x)) (coords S) (a.data.arrangement i)
  win : gained D x r ∨ gained (secondary D a E) x r

omit [DecidableEq K] [DecidableEq J] in
theorem Benefit.earned (hr : 2000 ≤ r) (ha : a.Valid D.L S)
    (he : E * pick D.L a.F = 1) (h : Benefit D a E S x) (j : ℕ)
    {Q : Matrix J I K} (hq : D.value x * Q * D.value x = D.value x) :
    reward (cols D.L) (coords S) (colours (r^8)) j + r^2432 ≤
    reward (cols (left (D.value x) Q (transported D x))) (coords S)
      (colours (r^8)) (j+(D.value x).rank) := by
  refine moved_earn (C := D.C) (X := scales x) (S := D.movement x)
    (U := (secondary D a E).movement x) (E := E)
    ha.data.parts ha.data.count (Budget.credit hr) (ha.data.retained h.tables) hq ?_
  rcases h.win with hv|hv
  · exact Or.inl hv.2
  · exact Or.inr ⟨h.groups,he,of_regular h.regular,of_regular hv.1,hv.2⟩

omit [DecidableEq K] in
theorem at_shift (v₀ : Data n p m K) {s : Support m}
    (hw : Within (active s) x) (ht : t' = t + x) :
    atPoint v₀ s t' = shift (atPoint v₀ s t) (Pencil.u v₀) (scales x) (v v₀) := by
  have eh : scales (masked s t') = scales (masked s t) + scales x := by
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hs : s i.1 = true
      · simp [scales,masked,hs,ht]
      · simp [scales,masked,hs,hw i.1 (by simpa [active_iff] using hs)]
    · simp [scales,hij]
  rw [atPoint_formula,atPoint_formula,shift,eh,Matrix.mul_add,Matrix.add_mul,add_assoc]

omit [DecidableEq K] in
theorem improve {E : Matrix a.F (Fin n) K} (hr : 2000 ≤ r)
    (hp : Elim.Pivot (atPoint v₀ s t) e P)
    (ha : a.Valid (baseInstance v₀ s t P).L (active s))
    (he : E * pick (baseInstance v₀ s t P).L a.F = 1)
    (h : Benefit (baseInstance v₀ s t P) a E (active s) x)
    (ht : t' = t + x) :
    potential v₀ s r t + r^2432 ≤ potential v₀ s r t' := by
  let D := baseInstance v₀ s t P
  let A := atPoint v₀ s t
  let B := atPoint v₀ s t'
  let U := Pencil.u v₀
  let V := v v₀
  let P₀ := keep P U V (D.movement x)
  obtain ⟨Q,hQ⟩ := some_inverse (D.value x)
  have hs : Resolves (feedback P U V) (scales x) (D.movement x) := of_regular h.regular
  have hw : Within (active s) x := fun i hi => h.within i (fun h' => hi (ha.sub h'))
  have hb : B = shift A U (scales x) V := at_shift v₀ hw ht
  have hrank : B.rank = A.rank + (D.value x).rank := by
    rw [hb]
    exact gain hp.exact hp.reflexive hs
  have hm : residual B P₀ = D.value x := by
    have hr : residual A P = 0 := sub_eq_zero.mpr hp.exact.symm
    rw [hb,show P₀ = _ from rfl, shift_residual A hs,hr,zero_add]
    rfl
  have hl : left B P₀ U = transported D x := by
    rw [hb]
    exact left_after A hs
  have hq' : B * finish B P₀ Q * B = B := finish_exact (by rw [hm]; exact hQ)
  have hp' : left B (finish B P₀ Q) U = left (D.value x) Q (transported D x) := by
    rw [left_finish,hm,hl,left,Matrix.mul_assoc]
  rw [potential_eq hp.exact,potential_eq hq']
  change _ ≤ reward (cols (left B (finish B P₀ Q) U)) _ _ B.rank
  rw [hp',hrank]
  exact h.earned hr ha he _ hQ

end Rank2.Large.Batch
