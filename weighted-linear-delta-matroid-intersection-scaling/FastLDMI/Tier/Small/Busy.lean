import FastLDMI.Tier.Small.Enter

/-! # Opening a marked small branch on the whole grid -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Tier.Small
open Arbor Traverse Stream Polar Polar.Frontier Pulse MM MM.Schur Material
open Emit (ordinal ordinal_len)
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {a b p q m n k H : ℕ} {x y : Traverse.State V K} {t : Policy}
  {r : Axis V} {s s' : Traverse.Entry V K} {e : V ≃ Fin m}
  {es : List (Traverse.Entry V K)} {F : Jobs V K k}
  {α β : Fin k} {i j h : Fin m} {u w : Fin n}
  {A B : Sq K (m+n)} {G L : Square K m k}
  {D : Finset (Fin m)} {Z : Finset V}


variable [DecidableEq K]

def busy (e : V ≃ Fin m) (s : Traverse.Entry V K) (u : Fin n) (A : Sq K (m+n)) := do
  let Y ← attach e s u A
  let h ← source n e s
  let f ← padded n e s
  let B ← Rectangular.total (ordinal (m+n)) Y h f
  insertion e s B

theorem busy_eq (r : Axis V) (e : V ≃ Fin m) (d : Good s) (c : s.frame = none)
    (w u : Fin n) (g : Alt A) :
    (busy e s u A).val = applyList A (tick r e s w u) := by
  rw [tick_eq r e c]
  simp only [busy,bind_val,attach_val,source_val,padded_val,
    Rectangular.total_eq _ (paint_alt g _),insertion_val r e d]
  rfl

def localFee (m n p : ℕ) := 320*(m+n+1)+p*(10+p*83)

def busyFee (n : ℕ) (e : V ≃ Fin m) (s : Traverse.Entry V K) :=
  localFee m n s.item.scope.card +
    80*(m+n+1)*(Rectangular.weight (Stream.spread n e s)+1)

omit [Fintype V] in
theorem busy_time (e : V ≃ Fin m) (s : Traverse.Entry V K) (u : Fin n) (A : Sq K (m+n)) :
    (busy e s u A).time ≤ busyFee n e s := by
  let p := Material.paint A (Pending.link K (e s.item.hub) u)
  let x := Rectangular.total (ordinal (m+n)) p (Fin.castAdd n (e s.origin)) (Stream.spread n e s)
  have b := padded_time n e s
  have q := Rectangular.total_time (ordinal (m+n)) p (Fin.castAdd n (e s.origin))
    (Stream.spread n e s)
  rw [ordinal_len] at q
  have k := insertion_time e s x.val
  simp only [busy,bind_time,attach_val,attach_time,source_time,source_val,padded_val,
    busyFee,localFee]
  unfold x p at *
  omega

end
end FastLDMI.Tier.Small
