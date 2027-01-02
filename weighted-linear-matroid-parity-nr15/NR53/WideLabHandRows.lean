import NR53.WideLabHiddenEntry

/-! Read the compressed forward action, with a genuine involution for auxiliary directions. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge Matrix Bands Phys.Bands.Level Tables
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n r D H d : ℕ} {i j k : Fin n} {x y : Cabinet F} {a : Tables}
  {L G : Set (Fin n)} {s p : Fin n → ℤ} {C C' : Matrix (Fin n) (Fin n) F}
  {root : Fin n → Fin n} {P : FamilyOut F (Fin n)}
  {u u' : Fin n → Pile F} {T v f : Fin n → Fin n → F} {B : Plate F n}
variable {ι : Type*} {Λ : ι → ℝ} {γ : Fin n → Bool} {δ : ℝ}
namespace Hidden
open Phys.Reader
open Wedge.Spin
variable {α β : Spin.Structure (Fin n)} {P₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {κ : Replace.Packet F} {X : Type} [Fintype X] {τ : Reprice.Task X n}
  {π σ : Fin n → ℤ} {R : Reduce.Peel.State F}
open Repair Repair.Actual Spin.Fold
variable {W M : (Fin n → F) →ₗ[F] (Fin n → F)} {μ : Fin n → Fin n}
  {Q : Fin n → F × F} {G₀ : Matrix (Fin n) (Fin n) F}
  {board : Flip.Board F} {Y : Set (Fin n)}
variable {E : (Fin n → F) ≃ₗ[F] (Fin n → F)} {mp : Mem (ℕ × F × F)}

theorem twinned [NeZero n] (τ : Reprice.Task X n) (γ : Fin n → Bool) :
    Function.Involutive (twin τ γ) := by
  intro i
  by_cases e : γ (Gauge.peer τ i) = γ i
  · simp [twin,e,Gauge.peer_next]
  simp [twin,e]

structure Forward (n r : ℕ) (R : Reduce.Peel.State F) (T : Fin n → Fin n → F) : Prop where
  basis : ∃ (E : (Fin n → F) ≃ₗ[F] (Fin n → F))
      (M : (Fin n → F) →ₗ[F] (Fin n → F)) (μ : Fin n → Fin n) (Q : Fin n → F × F),
    Replace.Press n (Replace.factor false (images n r R)) E ∧ Function.Involutive μ ∧
    Reduce.Peel.Good μ Q R.2.1 ∧ E.toLinearMap = Gauge.relabel M (Gauge.byPair μ Q) ∧
    ∀ i, M (T i) = axis F i

set_option maxHeartbeats 1200000 in
theorem Frame.forward [NeZero n]
    (h : Frame n (Recording.label τ) π p (signs (rowBits n r)) κ Y T)
    (u : ∀ i ∈ Y, ∀ j ∈ Y, Recording.label τ i = Recording.label τ j →
      signs (rowBits n r) i = signs (rowBits n r) j)
    (v : Callable n r y (Gauge.fresh κ π)) :
    Forward n r (Gauge.fresh κ π) T := by
  let γ := rowBits n r
  obtain ⟨α,P,A₀,l,a,k,t,m⟩ := h.saved
  subst Y
  have f := sign_odd γ
  obtain ⟨xs,o,_,r',β,U,b,e,_⟩ := Fold.ByOwner.forest t f
  obtain ⟨j,A,E,g,c,w,y⟩ := Fold.ByOwner.strip b f
  have old := k.trans o.symm
  have z := Reduce.stack r' old
  have g₀ := Gauge.lift_respects e.toSimilar a
  have d := pairings b g₀ (by rw [e.zone];exact u)
  let R := Gauge.fresh κ π
  have h₀ : Reduce.Peel.Gathers (twin τ γ) (Fold.fold xs) π R :=
    Reduce.Peel.gather z d (fun i => pad_axis _ _ _)
  have s := (e.trans g).flat (a.charge u)
  have k' : Kept (orderTag n R.1).Known false 0 j (Gauge.rawFee n R.2.2) p (signs γ) U A := by
    rw [show Gauge.rawFee n R.2.2 = posted (Fold.fold xs) π from funext h₀.2.2]
    exact c.kept h₀.1.2
  obtain ⟨B,t₀,v₀⟩ := v.portrait.primal (empty_job (h₀.1.1.trans c.length) s k')
  exact ⟨B,mat A₀,twin τ γ,_,v₀.press (NeZero.pos n) false,twinned τ γ,h₀.2.1,
    t₀.trans (Gauge.new_map w d y rfl),m⟩

theorem forward [NeZero n] (q : Verified x C (Recording.label τ) s) (z : r ≤ n)
    (b : x.1.1.1.1.1 = (n,r)) (e : s = tones n r)
    (t : Matched x (Recording.label τ) s)
    (h : Projection.Inverse x C (Recording.label τ) r D H T) :
    let a := tables n r D H x
    let y := keep a x
    Callable n r y (Observed.stack n y) → Forward n r (Observed.stack n y) T := by
  subst s
  intro a y
  have g := recorded q z b rfl h
  have d : Actual.record (Uncut.thin y) = Collect.extract (Roll.layer y) :=
    Collect.Splitter.strip_extract (Roll.layer y)
  rw [Observed.stack,d]
  exact g.forward (t.same q z)

/-! Invert an elementary two-column blend using only the two rows, including trivial and fixed directions. -/
def reversePair (mp : Mem (ℕ × F × F)) (i : ℕ) : ℕ × F × F :=
  let z := mp i
  if z.2.2 = 0 then (i,z.2.1⁻¹,0)
  else if z.1 = i then (i,(z.2.1+z.2.2)⁻¹,0)
  else
    let w := (mp z.1).2
    let det := z.2.1*w.1 - z.2.2*w.2
    (z.1,w.1/det,-z.2.2/det)

theorem pair_row (h : E.toLinearMap = Gauge.relabel M (Gauge.byPair μ Q)) (i : Fin n) :
    E (axis F i) = (Q i).1 • M (axis F i) + (Q i).2 • M (axis F (μ i)) := by
  have y : Matrix.toLin' (Gauge.byPair μ Q)ᵀ (axis F i) =
      (Q i).1 • axis F i + (Q i).2 • axis F (μ i) := by
    funext j
    exact dot_axis ((Gauge.byPair μ Q)ᵀ j) i
  change E.toLinearMap _ = _
  rw [h,Gauge.relabel,LinearMap.comp_apply,y,map_add,map_smul,map_smul]

theorem single_row {a : F} (h : E (axis F i) = a • M (axis F i)) :
    M (axis F i) = a⁻¹ • E (axis F i) := by
  have g : a ≠ 0 := by
    intro w
    have e := E.injective (h.trans (by rw [w,zero_smul,map_zero] : _ = E 0))
    have t := congrFun e i
    simp [axis] at t
  rw [h,inv_smul_smul₀ g]

theorem other_row {a b c d : F} (g : i ≠ j) (t : b ≠ 0)
    (e : E (axis F i) = a • M (axis F i) + b • M (axis F j))
    (v : E (axis F j) = c • M (axis F i) + d • M (axis F j)) :
    M (axis F i) =
      (d / (a*d-b*c)) • E (axis F i) + (-b / (a*d-b*c)) • E (axis F j) := by
  have f : E (d • axis F i - b • axis F j) = (a*d-b*c) • M (axis F i) := by
    rw [map_sub,map_smul,map_smul,e,v]
    module
  have h : a*d-b*c ≠ 0 := by
    intro w
    have l := E.injective (f.trans (by rw [w,zero_smul,map_zero] : _ = E 0))
    have p := congrFun l j
    simp [axis,g.symm,t] at p
  rw [map_sub,map_smul,map_smul] at f
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_comm d,mul_comm (-b),mul_smul,mul_smul,
    ← smul_add,neg_smul,← sub_eq_add_neg,f,inv_smul_smul₀ h]

/-! Read exactly the partner stored by the compressed pair operation. -/
theorem reverse_row (u : Reduce.Peel.Good μ Q mp) (w : Function.Involutive μ)
    (h : E.toLinearMap = Gauge.relabel M (Gauge.byPair μ Q)) (i : Fin n) :
    ∃ j : Fin n, (reversePair mp i.val).1 = j.val ∧
      M (axis F i) = (reversePair mp i.val).2.1 • E (axis F i) +
        (reversePair mp i.val).2.2 • E (axis F j) := by
  obtain ⟨e,o⟩ := u i
  have r := pair_row h i
  by_cases v : (mp i.val).2.2 = 0
  · have q : (Q i).2 = 0 := by rw [← e,v]
    rw [q,zero_smul,add_zero] at r
    exact ⟨i,by simp [reversePair,v],by simpa [reversePair,v,e,q] using single_row r⟩
  have y := o.resolve_left v
  have a : (Q i).2 ≠ 0 := by rw [← e];exact v
  by_cases b : μ i = i
  · rw [b,← add_smul] at r
    exact ⟨i,by simp [reversePair,v,y,b],by simpa [reversePair,v,e,y,a,b] using single_row r⟩
  have g := pair_row h (μ i)
  rw [w i,add_comm] at g
  have z := other_row (Ne.symm b) a r g
  have l : (μ i).val ≠ i.val := fun f => b (Fin.ext f)
  exact ⟨μ i,by simp [reversePair,v,y,l],by
    simpa [reversePair,e,a,y,l,(u (μ i)).1] using z⟩

end Hidden

end NR53.Branched.Rescan.Period
