import FastLDMI.Tier.Install.Visible

/-! # Assembling the ledger, directory and tree in the same execution -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Install
open Polar Arbor Sectional Numeric Scaling Traverse Pulse Rewrite
noncomputable section
variable {T I K : Type} [DecidableEq T] [DecidableEq I] [Fintype T] [Fintype I] [Field K]
  {A : Mat (Axes T I) K} {c : Record I} {U t : Finset T} {p : T → ℤ} {w : I → ℤ}
  {P Q : Book (Axes T I) K} {u u₀ : Store (Axes T I) K} {Y Z : Bin (Axes T I) K}
  {M N : Polar.Change (Axes T I) K} {C d : Finset I}
  {D : Finset (Axes T I)} {x : Traverse.State (Axes T I) K}
  {S : Selection (Axes T I) K} {o : Axes T I → ℤ}

variable {m k : ℕ} {e : Axes T I ≃ Fin m} {r : Axis (Axes T I)}
  {F : Stream.Jobs (Axes T I) K k} {J : Finset (Fin m)}
  {X : Stream.Square K m k} {R : Matrix (Fin k) (Fin m) K} {v : Reform.Archive K k m}
  {policy : Policy} {z : Route.Locus policy F} {θ : Axes T I → Axes T I}


structure Snapshot (T I K : Type) where
  saved : Record I
  bank : Bin (Axes T I) K
  tree : Store (Axes T I) K

variable [DecidableEq K]

def execute (r : Axis (Axes T I)) (a : Axis T) (b : Axis I)
    (c : Record I) (t : Finset T) (p : T → ℤ) (w : I → ℤ)
    (x : Traverse.State (Axes T I) K) (e : Axes T I ≃ Fin m)
    (F : Stream.Jobs (Axes T I) K k) (v : Reform.Archive K k m)
    (J : Finset (Fin m)) : Pulse (Snapshot T I K) := do
  let D ← selected r e J
  let S ← roots r x
  let g ← ref x.m
  let θ ← heads r g S D
  let f ← partners r
  let y ← sealed r f x e F v D θ
  let C ← seen b x
  let d ← real r x D
  let u ← stamp a b c C t p w d
  let Z ← fst y
  let z ← snd y
  ref (Snapshot.mk u Z z)

theorem via {A B : Type} {p : Pulse A} {x : A} (h : p.val = x) {f : A → Pulse B} :
    (p >>= f).val = (f x).val := by subst x; exact bind_val p f

theorem execute_val (r : Axis (Axes T I)) (a : Axis T) (b : Axis I)
    (c : Record I) (t : Finset T) (p : T → ℤ) (w : I → ℤ)
    (x : Traverse.State (Axes T I) K) (e : Axes T I ≃ Fin m)
    (F : Stream.Jobs (Axes T I) K k) (v : Reform.Archive K k m)
    (J : Finset (Fin m)) :
    let D := pull e J
    let θ := (heads r x.m (frontier x) D).val
    (execute r a b c t p w x e F v J).val =
      Snapshot.mk (corrected c (seen b x).val t p w x D)
        (bin r x θ (incoming e v)) (rebuild r FastLDMI.mate x e F v D θ) := by
  rw [execute,via (selected_val ..),via (roots_val ..),via (ref_val _),
    bind_val,via (partners_val _),via (sealed_val ..),bind_val,via (real_val ..),
    via (stamp_val ..)]
  rfl

theorem execute_time (r : Axis (Axes T I)) (a : Axis T) (b : Axis I)
    (c : Record I) (t : Finset T) (p : T → ℤ) (w : I → ℤ)
    (x : Traverse.State (Axes T I) K) (e : Axes T I ≃ Fin m)
    (F : Stream.Jobs (Axes T I) K k) (v : Reform.Archive K k m)
    (J : Finset (Fin m)) (h : k ≤ r.len) :
    (execute r a b c t p w x e F v J).time ≤ 4200*(r.len+1)^2 := by
  have y : r.len = a.len + (b.len+b.len) := by simp [Axis.length_eq,Axes]
  have g : (execute r a b c t p w x e F v J).Ensures (fun _ => True)
      (4+r.len*11+1+(4+r.len*64+1+(2+(8+r.len*44+1+(4+r.len*16+1+
      (3600*(r.len+1)^2+1+(4+b.len*52+1+(4+r.len*64+1+(96*(r.len+1)+1+7))))))))) := by
    unfold execute
    apply after_time (selected_time ..)
    apply after_time (roots_time ..)
    apply local_read
    apply after_time (heads_time ..)
    apply after_time (partners_time ..)
    apply after_time (sealed_time _ _ _ _ _ _ _ _ h)
    apply after_time (seen_time ..)
    apply after_time (real_time ..)
    apply after_time (stamp_time _ _ r ..)
    exact ⟨trivial,le_rfl⟩
  exact g.2.trans (by nlinarith)


end
end FastLDMI.Tier.Install
