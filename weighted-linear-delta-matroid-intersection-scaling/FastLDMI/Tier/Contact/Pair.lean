import FastLDMI.Tier.Contact.Return

/-! # Couple the complete and restricted free passes on every recursive interval -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Tier.Contact
open Forced Visible Pass Arbor Traverse Stream Focus Polar Polar.Frontier Pulse MM MM.Schur Material
open Emit (ordinal ordinal_len)
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {a b p q m n k H : ℕ} {x y : Traverse.State V K} {t : Policy}
  {r : Axis V} {s s' : Traverse.Entry V K} {e : V ≃ Fin m}
  {es : List (Traverse.Entry V K)} {F : Jobs V K k}
  {α β : Fin k} {i j h : Fin m} {u w : Fin n}
  {A B : Sq K (m+n)} {G L : Square K m k}
  {D : Finset (Fin m)} {Z : Finset V}
  {z : Route.Locus t F} {M : Sq K m} {R : Matrix V V K}
  {X Y : Square K m k} {W : Rect K k m}
  {o : Adapt.Output K k m} {s₀ : Adapt.Stage K m}
  {f : Fin m → K} {q₀ : Fin m → ℤ}
  {Y₀ Y₁ Y₂ P Q L₀ L₁ E₀ : Sq K m}
  {v : Visible.Inputs K m k} {c : Fin m → Prop} {J : Matrix (Fin m) (Fin m) (Option K)}


def agrees (t : Policy) (e : V ≃ Fin m) (D : Finset (Fin m)) (F : Jobs V K k)
    (n : ℕ) (A B : Sq K m) :=
  ∀ β : Fin k, β.val < n → idle t e D F β → Trial.EqualOn (band e F β) A B

def backward (t : Policy) (e : V ≃ Fin m) (D : Finset (Fin m)) (F : Jobs V K k) :=
  Pass.keep (idle t e D F) (localPrior e F)

def restricted (t : Policy) (e : V ≃ Fin m) (D : Finset (Fin m)) (F : Jobs V K k)
    (o : Adapt.Output K k m) :=
  Pass.keep (idle t e D F) (localNote e F o)

def complete (t : Policy) (e : V ≃ Fin m) (D : Finset (Fin m)) (F : Jobs V K k)
    (o : Adapt.Output K k m) :=
  Pass.keep (idle t e D F) (note e F o)

def partialRun (t : Policy) (e : V ≃ Fin m) (D : Finset (Fin m)) (F : Jobs V K k)
    (o : Adapt.Output K k m) (B : Sq K m) (n : ℕ) (h : n ≤ k) (A : Sq K m) (T : Record K m) :=
  Pass.up (restricted t e D F o) n h (Pass.down (backward t e D F) n h A + B,T)

def fullRun (t : Policy) (e : V ≃ Fin m) (D : Finset (Fin m)) (F : Jobs V K k)
    (o : Adapt.Output K k m) (B : Sq K m) (n : ℕ) (h : n ≤ k) (A : Sq K m) (T : Record K m) :=
  Pass.up (complete t e D F o) n h (Pass.down (sweep t e D F) n h A + B,T)

theorem agrees.before (u : agrees t e D F (α.val+1) P Q) (d : Regular t F) :
    agrees t e D F α.val (backward t e D F α P) (sweep t e D F α Q) := by
  intro β h v
  by_cases b : idle t e D F α
  · rw [backward,sweep,keep_true b,keep_true b]
    exact restricted_prior d h (u α (Nat.lt_succ_self _) b) (u β (by omega) v)
  rw [backward,sweep,keep_false b,keep_false b]
  exact u β (by omega) v

theorem pair (d : Regular t F) (g : Sound z e D o) (p : Sectional.Aligned (z.group e 0) E₀)
    (h : n ≤ k) (u : agrees t e D F n P Q) (T : Record K m) :
    ∃ Z : Record K m,
      partialRun t e D F o E₀ n h P T = (P + change t e D F o E₀ n h,Z) ∧
      fullRun t e D F o E₀ n h Q T = (Q + change t e D F o E₀ n h,Z) := by
  induction n generalizing P Q with
  | zero => exact ⟨T,rfl,rfl⟩
  | succ n ih =>
    let α : Fin k := ⟨n,h⟩
    obtain ⟨Z,y,w⟩ := ih α.isLt.le (agrees.before (α:=α) u d)
    have x := g.aligned p α.isLt.le
    unfold partialRun fullRun at *
    rw [Pass.down_step _ α,Pass.down_step _ α,Pass.up_step _ α,Pass.up_step _ α,
      y,w,show change t e D F o E₀ (n+1) h = contribution t e D F o α (change t e D F o E₀ n α.isLt.le) from rfl]
    by_cases v : idle t e D F α
    · rw [restricted,complete,contribution,backward,sweep,if_pos v,
        keep_true v,keep_true v,keep_true v,keep_true v]
      refine ⟨capture e F α (prior e F α Q + change t e D F o E₀ n α.isLt.le) Z,?_,?_⟩
      · exact Prod.ext (g.restore x v P) (capture_eq
          ((localPrior_agrees (d.good α) (u α (Nat.lt_succ_self n) v)).add _) _)
      exact Prod.ext (g.undo v Q _) rfl
    rw [restricted,complete,contribution,backward,sweep,if_neg v,
      keep_false v,keep_false v,keep_false v,keep_false v]
    exact ⟨Z,rfl,rfl⟩

theorem Sound.same (g : Sound z e D o) (d : Regular t F)
    (p : Sectional.Aligned (z.group e 0) E₀) (P : Sq K m) (T : Record K m) :
    partialRun t e D F o E₀ k le_rfl P T = fullRun t e D F o E₀ k le_rfl P T := by
  obtain ⟨_,a,b⟩ := pair (P:=P) (Q:=P) d g p le_rfl (fun _ _ _ _ _ _ _ => rfl) T
  exact a.trans b.symm

end
end FastLDMI.Tier.Contact
