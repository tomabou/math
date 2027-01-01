import FastLDMI.Wipe.Bridge

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Wipe
open Arbor Polar Unroll Shear Pulse Parcel Spool
noncomputable section
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype W] [DecidableEq W] {C U D : Finset V} {i j : V} {A : Matrix V W K}
  {a n d k t z m h l β : ℕ} {v : Axis V} {w : Axis W}
  {T : MM.Seed} {P : Input V K} {s : Fin k → Event V K} {o : Event V K} 
  {r : List (Event V K)} {q q' : V → ℤ} {f g : ℤ → ℕ} {x y : ℤ}
  {M R p : ℕ} {Z : List (Move V K)} {b : Bool} {u : Fin k} {w₀ : Unroll.Path P U s}
open Ridge Crossing Scant Peel
variable {J : Finset (Fin k)} {c : Fin k → ℕ}
variable {H B G : Finset (Fin k)} {α γ ρ : Fin k}
variable {B₀ A₀ : Matrix V V K} {L : List (Term V V K)} {δ ω : V → K} {r₀ : List V}
open Thaw
variable (j₀ : Item V K) (xs : List (Item V K)) (v₁ : Axis V) (D₀ : Finset V)
  (l₀ h₀ : ℕ) (r₁ : List (Event V K))

theorem pick_one (j : Item V K) (z : List (Event V K) × List (Item V K)) :
    Bridge picks (pick (item j₀) (item j) (picks z)) (pick j₀ j z) := by
  constructor <;> simp only [pick,bind_val,bind_time,ref_val,ref_time,fst,snd,bit,Pulse.lt,plus,
    test_time,test_val,Pulse.cons,Pulse.join,item,erase,picks] <;> split_ifs <;> rfl

theorem select : Bridge picks (sift (item j₀) (xs.map item)) (sift j₀ xs) :=
  traverse xs (a:=ref) (f:=item) (d:=item) (y:=([],[])) (b:=pick j₀) (b₀:=pick (item j₀)) (fun _ => ⟨rfl,rfl⟩) (pick_one j₀) rfl

theorem tags : Bridge (List.map item) (Thaw.labels v₁ (r₁.map erase)) (Thaw.labels v₁ r₁) :=
  traverse r₁ (a:=Thaw.label v₁) (f:=erase) (g:=List.map item) (b:=Pulse.cons) (b₀:=Pulse.cons) (y:=[]) (d:=item) (fun _ => ⟨rfl,rfl⟩) (fun _ _ => ⟨rfl,rfl⟩) rfl

theorem enroll_one (o : Event V K) (xs : List (Item V K)) :
    Bridge (List.map item) (enroll v₁ D₀ l₀ h₀ (erase o) (xs.map item))
      (enroll v₁ D₀ l₀ h₀ o xs) := by
  constructor <;> simp only [enroll,bind_val,bind_time,ref_val,ref_time,erase,
    test_time,test_val,Pulse.cons,Pulse.join,item] <;> split <;> rfl

theorem index_all : Bridge (List.map item) (index v₁ D₀ l₀ h₀ (r₁.map erase))
    (index v₁ D₀ l₀ h₀ r₁) :=
  traverse r₁ (a:=ref) (f:=erase) (b:=enroll v₁ D₀ l₀ h₀) (b₀:=enroll v₁ D₀ l₀ h₀) (y:=[]) (d:=erase) (fun _ => ⟨rfl,rfl⟩) (enroll_one v₁ D₀ l₀ h₀) rfl

end
end FastLDMI.Wipe
