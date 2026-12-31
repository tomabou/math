import NR53.ReserveEffects
import NR53.PinConsensus
import NR53.DelayedSealed

/-! Read only a header and the scalar indices of its parent. A valid representation of the same matrix may be supplied by the caller. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ}
open Front
variable {d : Ids} {f : ℕ → ℕ}
open Matrix Skew Skew.Hubs Skew.Hubs.Delayed Classical
variable {U H : Type} [Fintype H] [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {M : Table F H (Fin n)}
  {L : Posted F (Fin n)} {σ : Fin n → ℕ}
  {p : Pane F} {q : Index} {u : Stick F} {z y : Fin n → F} {a b : Fin n}
variable {g₀ g₁ : H} {o : Log F} {d₀ : I → ℝ}
variable {r₀ r₁ : Dir} {x₀ : Data F} {h₀ : Header} {f₀ : ℕ → Prop}
variable {v w v₀ v₁ : Desk F H (Fin n)} {A B : Set (Fin n)} {P : Fin n → Prop}
variable {z₀ z₁ : Office F}

section

def rebase (z : Office F) (x : Data F) : Office F := (((x,z.1.1.2),z.1.2),z.2)
def report (z : Office F) (k i : ℕ) : Front.Card F :=
  (card z k i,(parent z.1.1 (boss z k i)).2)
def finalDesk (z : Office F) (k : ℕ) : MapData F :=
  (z.1.1.1,z.1.1.2.1,fun _ => 0,tab (zeroCard 0) z.1.1.1.1.1 (report z k))
def publish (z : Office F) (x : Data F) (k : ℕ) := reselect (finalDesk (rebase z x) k)

namespace Implements
variable (m₀ : Implements R z₀ k v)
include m₀

theorem rebase_ok (d : InputOK R x₀) : Implements R (rebase z₀ x₀) k v :=
  ⟨⟨⟨d,m₀.writes.book,m₀.writes.time,m₀.writes.order⟩,m₀.writes.back,m₀.writes.source,
    m₀.writes.next⟩,m₀.links⟩

theorem at_hub (a : Fin n) :
    lookup (finalDesk z₀ k).1 (finalDesk z₀ k).2 a.val =
      (title (v.M (R.ofAxis a)),(parent z₀.1.1 (z₀.1.2.1 (v.M (R.ofAxis a)).time)).2) := by
  let i := R.hub (R.ofAxis a)
  have e : i.val < z₀.1.1.1.1.1 := i.isLt.trans_eq m₀.writes.data.length.symm
  have h : R.ofAxis i = R.ofAxis a := R.own _
  simp only [lookup,finalDesk,slot,ite_true,m₀.writes.data.hub]
  rw [tab_in _ _ e,report,boss,m₀.card_eq i,h]
  rfl

theorem entry (g : Delayed.Frame E v.M v.L v.order) (a : Fin n)
    (d : (v.M (R.ofAxis a)).live) (b : Fin n) :
    Front.read (finalDesk z₀ k).1 (lookup (finalDesk z₀ k).1 (finalDesk z₀ k).2 a.val) b.val =
      (v.M (R.ofAxis a)).entry b := by
  have e := m₀.writes.lookup (g.parent _ d).issued
  have y := m₀.writes.parent_line g a d e b
  rw [m₀.at_hub]
  simp only [Front.read,parent,title,finalDesk,e] at y ⊢
  exact y

end Implements

end

/-! The final directory implements exactly the map used in the next cabinet. Only entries in the member's own part and its pin are needed. -/
namespace Implements
variable (m₀ : Implements R z₀ k v)
  (h : Closed E v.M v.L v.order) (w₀ : E.Visible)

include m₀ h w₀

theorem marks (i : Fin n) :
    markAt (finalDesk z₀ k) i.val = ((h.sealed.guide w₀).point i).val := by
  rw [markAt,m₀.at_hub]
  rfl

theorem flags (i : Fin n) :
    wideAt (finalDesk z₀ k) i.val = true ↔ E.full (R.ofAxis i) := by
  rw [wideAt,m₀.at_hub]
  simp only [title,ite_eq_left_iff,imp_false,not_not,Bool.false_eq_true]
  exact h.sealed.status w₀

theorem speeds (i : Fin n) :
    rateAt (finalDesk z₀ k) i.val = (h.sealed.guide w₀).velocity i := by
  have t : (lookup (finalDesk z₀ k).1 (finalDesk z₀ k).2 i).1.2.1 = 0 ↔ E.dark (R.ofAxis i) := by
    rw [m₀.at_hub,← not_iff_not]
    simpa [title,Cell.live,shade,Nat.pos_iff_ne_zero] using
      (h.sealed.awake (k := R.ofAxis i) w₀)
  by_cases n : E.dark (R.ofAxis i)
  · exact (ite_eq_left (t.mpr n)).trans (((h.sealed.guide w₀).waits _).mpr n).symm
  by_cases b : E.full (R.ofAxis i)
  · simp [rateAt,t,n,(m₀.flags h w₀ i).mpr b,m₀.marks h w₀,Guide.velocity,
      Guide.active,b,Fin.val_inj]
  · have y : wideAt (finalDesk z₀ k) i = false := by simpa using mt (m₀.flags h w₀ i).mp b
    have z : (finalDesk z₀ k).1.2.1 i.val = (R.hub (R.ofAxis i)).val := m₀.writes.data.hub i
    simp [rateAt,t,n,y,Guide.velocity,Guide.active,b,z,Fin.val_inj]

theorem factors (i : Fin n) :
    factorAt (finalDesk z₀ k) i.val = (h.sealed.guide w₀).coeff i := by
  by_cases b : E.full (R.ofAxis i)
  · simp only [factorAt,(m₀.flags h w₀ i).mpr b,↓reduceIte,m₀.marks h w₀,Fin.val_inj,
      Guide.coeff,b,true_and]
    split
    next e => exact (ite_eq_right (not_ne_iff.mpr e)).symm
    · have m : (v.M (R.ofAxis i)).live := h.touched _ ((h.sealed.status w₀).mpr b)
      obtain ⟨c,p,q⟩ := h.scale m b
      have y := congrFun q i
      have r := congrFun q (v.M (R.ofAxis i)).pin
      have l : R.leader v.M (R.ofAxis (v.M (R.ofAxis i)).pin) =
          R.leader v.M (R.ofAxis i) :=
        congrArg (fun t : Cell F (Fin n) => R.ofAxis t.pin) (h.anchor (R.ofAxis i))
      simp only [Hubs.line,slice,Function.comp_apply,l,↓reduceIte,Pi.smul_apply,smul_eq_mul]
        at y r
      rw [m₀.entry h.toFrame i m,m₀.entry h.toFrame i m]
      change (v.M (R.ofAxis i)).entry i /
          (v.M (R.ofAxis i)).entry (v.M (R.ofAxis i)).pin =
        E.row (R.ofAxis i) i / E.row (R.ofAxis i) (v.M (R.ofAxis i)).pin
      rw [y,r,mul_div_mul_left _ _ p]
  · have y : wideAt (finalDesk z₀ k) i = false := by simpa using mt (m₀.flags h w₀ i).mp b
    simp [factorAt,y,Guide.coeff,b]

theorem shows : Shows (finalDesk z₀ k) (h.sealed.guide w₀) :=
  ⟨m₀.marks h w₀,m₀.flags h w₀,m₀.speeds h w₀,m₀.factors h w₀⟩

theorem publish_eq (d : InputOK R x₀) :
    publish z₀ x₀ k = guided x₀ :=
  ((m₀.rebase_ok d).shows h w₀).canonical_scan d w₀

end Implements

end NR53.Reserve
