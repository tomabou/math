import FastLDMI.Tier.Surface.Old

/-! # Add the low contacts entry by entry in the backward local pass -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Tier.Surface
open Contact Forced Visible Pass Arbor Traverse Stream Focus Polar Polar.Frontier Pulse MM MM.Schur Material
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


def plusCell (e : V ≃ Fin m) (s : Traverse.Entry V K) (i j : Fin m) (a : K) := do
  let g ← ref e.symm
  let u ← Pulse.read g i
  let v ← Pulse.read g j
  let f ← ref s.item
  let y ← ref f.low
  let B ← ref y.B
  let b ← Pulse.cell B u v
  fadd a b

def addLow (e : V ≃ Fin m) (s : Traverse.Entry V K) (A : Sq K m) := do
  let v ← members e s
  Rectangular.edit (plusCell e s) v v A

def before (e : V ≃ Fin m) (_ : Fin k) (s : Traverse.Entry V K) (A : Sq K m) := do
  let Y ← old e s A
  addLow e s Y

def localFee (m n : ℕ) := 160+200*m+240*n^2

omit [Fintype V]

theorem addLow_val (e : V ≃ Fin m) (F : Jobs V K k) (α : Fin k) (A B : Sq K m) :
    (addLow e (F α) (Contact.patch e F α A B)).val =
      Contact.patch e F α A (B + Stream.contact e (F α)) := by
  ext i j
  rw [addLow,bind_val,Rectangular.edit_val _ _ (members_nodup ..) (members_nodup ..)]
  by_cases v : Contact.both e F α i j
  · rw [if_pos ((together ..).mpr v),patch_on _ _ v,patch_on _ _ v,
      Matrix.add_apply,Stream.contact,Matrix.of_apply,
      if_pos (show e.symm i ∈ (F α).item.scope ∧ e.symm j ∈ (F α).item.scope from v)]
    rfl
  rw [if_neg (mt (together ..).mp v),patch_off _ _ v,patch_off _ _ v]

theorem addLow_time (e : V ≃ Fin m) (s : Traverse.Entry V K) (A : Sq K m) :
    (addLow e s A).time ≤ 12+m*48+s.item.scope.card*(10+s.item.scope.card*63) := by
  have p := members_time e s
  have q := Rectangular.edit_time (d₀:=plusCell e s) (n:=32)
    (by intro i j a; simp only [plusCell,bind_time,ref_time,Pulse.read,cell_time,fadd]; decide)
    (members e s).val (members e s).val A
  rw [members_len,show 32+31 = 63 by decide] at q
  rw [addLow,bind_time]
  omega

theorem before_val (e : V ≃ Fin m) (F : Jobs V K k) (α : Fin k) (a : Alt P) :
    (before e α (F α) P).val = localPrior e F α P := by
  rw [before,bind_val,old_val e F α a]
  exact addLow_val ..

theorem before_time (e : V ≃ Fin m) (F : Jobs V K k) (u : tiny t F α) (A : Sq K m) :
    (before e α (F α) A).time ≤ localFee m t.threshold := by
  have p := old_time e (F α) A
  have q := addLow_time e (F α) (old e (F α) A).val
  have b : (F α).item.scope.card < t.threshold := lt_of_not_ge u
  rw [before,bind_time]
  unfold localFee
  nlinarith

end
end FastLDMI.Tier.Surface
