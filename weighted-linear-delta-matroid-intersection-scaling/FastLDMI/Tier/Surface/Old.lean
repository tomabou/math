import FastLDMI.Tier.Surface.Scope

/-! # Reverse the old fan only inside its branch -/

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


def localRow (e : V ≃ Fin m) (s : Traverse.Entry V K) :=
  tab (ordinal m) (Stream.cellAt (n:=0) e s)

def old (e : V ≃ Fin m) (s : Traverse.Entry V K) (A : Sq K m) := do
  let u ← ref s.origin
  let g ← ref e.toFun
  let h ← Pulse.read g u
  let f ← localRow e s
  let v ← members e s
  Rectangular.apply (ordinal m) A h f v v

omit [Fintype V]

omit [DecidableEq V] in
theorem localRow_val (e : V ≃ Fin m) (s : Traverse.Entry V K) :
    (localRow e s).val = Stream.ray e s := by
  ext i
  change (Stream.cellAt (n:=0) e s i).val = _
  rw [Stream.cellAt_val (n:=0),Stream.spread,dif_pos i.isLt]

omit [DecidableEq V] in
theorem localRow_time (e : V ≃ Fin m) (s : Traverse.Entry V K) :
    (localRow e s).time ≤ 4+m*60 :=
  (tab_le (ordinal m) (Stream.cellAt_time (n:=0) e s)).trans (by rw [ordinal_len])

theorem old_val (e : V ≃ Fin m) (F : Jobs V K k) (α : Fin k) (a : Alt P) :
    (old e (F α) P).val =
      let L := Stream.linear e (F α)
      Contact.patch e F α P (Lᵀ * P * L) := by
  simp only [old,bind_val,ref_val,Pulse.read,show e.toFun = ⇑e by rfl,localRow_val,located_val e F α a,
    Stream.ray,row_fork,Stream.linear]

theorem old_time (e : V ≃ Fin m) (s : Traverse.Entry V K) (A : Sq K m) :
    (old e s A).time ≤ 32+m*119+s.item.scope.card*(14+s.item.scope.card*73) := by
  have p := localRow_time e s
  have q := members_time e s
  have v := Rectangular.apply_time (ordinal m) A (e s.origin) (Stream.ray e s)
    (members e s).val (members e s).val
  rw [ordinal_len,members_len] at v
  simp only [old,bind_time,ref_val,ref_time,Pulse.read,show e.toFun = ⇑e by rfl,localRow_val]
  omega

end
end FastLDMI.Tier.Surface
