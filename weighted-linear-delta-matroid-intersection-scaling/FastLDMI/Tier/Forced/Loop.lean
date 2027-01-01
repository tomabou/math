import FastLDMI.Tier.Forced.Stage

/-! # Sum the actual rewind work across all stages -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Tier.Forced
open Visible Pass Arbor Traverse Stream Focus Polar Polar.Frontier Pulse MM MM.Schur Material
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


variable [DecidableEq K]

def base (z : Route.Locus t F) (e : V ≃ Fin m) (D : Finset (Fin m)) (pos : 0 < m) :=
  (Adapt.start K pos k (Reform.start e (z.stage 0).q D)).value

theorem initial (z : Route.Locus t F) (e : V ≃ Fin m) (D : Finset (Fin m))
    (W : Rect K k m) (pos : 0 < m) : History z e D W (base z e D pos) 0 :=
  ⟨(Adapt.start_spec true pos W _ _ _).1,by intro i h; omega,by intro i h; omega⟩

def rate (m k : ℕ) := 193+m*182+24*k

theorem loop (a : Trial.Answers e F X D W) (d : Regular t F) (w : Thin z)
    (u : Route.Candidate z r e R X D) (pos : 0 < m) (h : n ≤ k) :
    let p := steps (base z e D pos)
      (stage pos t r e D F W (Reform.zones e F) (Reform.lengths F)) n h
    History z e D W p.val n ∧
      p.time ≤ 3+n*rate m k + 12*Adapt.spent p.val.step (Reform.zones e F) n := by
  induction n with
  | zero =>
    refine ⟨initial z e D W pos,?_⟩
    rw [Nat.zero_mul,Nat.add_zero]
    exact Nat.le_add_right _ _
  | succ n ih =>
    let α : Fin k := ⟨n,h⟩
    let f := stage pos t r e D F W (Reform.zones e F) (Reform.lengths F)
    obtain ⟨x,b⟩ := ih α.isLt.le
    obtain ⟨y,j,g⟩ := stage_spec (α:=α) x a d w u pos
    rw [steps]
    simp only [bind_time,bind_val,ref_val,ref_time,Pulse.plus]
    refine ⟨y,?_⟩
    dsimp only [α] at j g b
    rw [j,Nat.succ_mul]
    unfold rate at *
    omega

def calculate (pos : 0 < m) (t : Policy) (r : Axis V) (e : V ≃ Fin m)
    (D : Finset (Fin m)) (F : Jobs V K k) (W : Rect K k m) (Z : TimeSplit.Zones k m)
    (l : Fin k → ℤ) (q : Fin m → ℤ) := do
  let v ← invoke (Adapt.start K pos k q)
  steps v (stage pos t r e D F W Z l) k le_rfl

def calcFee (m k H : ℕ) := 5+64*(m+k)+k*rate m k + 12*m*H^2

theorem calculate_spec (a : Trial.Answers e F X D W) (d : Regular t F) (w : Thin z)
    (u : Route.Candidate z r e R X D) (pos : 0 < m) (g : Reform.Geometry e F H) :
    (calculate pos t r e D F W (Reform.zones e F) (Reform.lengths F)
      (Reform.start e (z.stage 0).q D)).Ensures (fun o => History z e D W o k) (calcFee m k H) := by
  let s := steps (base z e D pos)
    (stage pos t r e D F W (Reform.zones e F) (Reform.lengths F)) k le_rfl
  have c := (Adapt.start_spec true pos W (Reform.zones e F) (Reform.lengths F)
    (Reform.start e (z.stage 0).q D)).2
  obtain ⟨y,p⟩ := loop a d w u pos (le_refl k)
  have v := Adapt.spent_bound g.cap s.val.step
  refine ⟨y,?_⟩
  rw [calculate,bind_time,invoke_time,invoke_val]
  unfold calcFee
  unfold s base at *
  rw [Nat.mul_assoc 12]
  omega

end
end FastLDMI.Tier.Forced
