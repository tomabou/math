import FastLDMI.Tier.Surface.Before

/-! # A scalar optional cell is assigned exactly once -/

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


def enter (A : Sq K m) (i j : Fin m) (x : Option K) :=
  Pulse.cases x (fun _ => do
    let y ← Pulse.cell A i j
    Batch.putSome y) Batch.putSome

def record (e : V ≃ Fin m) (s : Traverse.Entry V K) (A : Sq K m) (J : Contact.Record K m) := do
  let v ← members e s
  Rectangular.edit (enter A) v v J

def init (K : Type) (m : ℕ) :=
  fill (ordinal m) (ordinal m) fun _ _ => ref (none : Option K)

omit [Field K] [Fintype V]

omit [DecidableEq V] in
theorem init_val (K : Type) (m : ℕ) : (init K m).val = Contact.empty K m := rfl

omit [DecidableEq V] in
theorem init_time (K : Type) (m : ℕ) : (init K m).time ≤ 6+m*(8+m*5) :=
  (fill_time (ordinal m) (ordinal m) (p:=fun _ _ => ref (none : Option K))
    (n:=1) (fun _ _ => le_rfl)).trans (by rw [ordinal_len])

theorem record_val (e : V ≃ Fin m) (F : Jobs V K k) (α : Fin k)
    (A : Sq K m) (J : Contact.Record K m) :
    (record e (F α) A J).val = capture e F α A J := by
  ext i j
  rw [record,bind_val,Rectangular.edit_val _ _ (members_nodup ..) (members_nodup ..)]
  by_cases v : Contact.both e F α i j
  · rw [if_pos ((together ..).mpr v),Contact.store _ _ v]
    unfold enter Contact.save; cases J i j <;> rfl
  rw [if_neg (mt (together ..).mp v),omit_pair _ _ v]

theorem record_time (e : V ≃ Fin m) (s : Traverse.Entry V K)
    (A : Sq K m) (J : Contact.Record K m) :
    (record e s A J).time ≤ 12+m*48+s.item.scope.card*(10+s.item.scope.card*47) := by
  have p := members_time e s
  have q := Rectangular.edit_time (d₀:=enter A) (n:=16)
    (by intro i j a; cases a <;>
      simp only [enter,cases_time,bind_time,cell_time,Batch.putSome,ref_time] <;> decide)
    (members e s).val (members e s).val J
  rw [members_len,show 16+31 = 47 by decide] at q
  rw [record,bind_time]
  omega

end
end FastLDMI.Tier.Surface
