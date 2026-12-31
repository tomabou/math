import NR53.BundleReachCover
import NR53.BundleReachVolume

/-! Derive terminal inputs from the current physical state, alarm list, and a constant empty placeholder. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Bundle
open NR53.Reserve.Splice
open Front Panel Scope OrderTree
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m i j k : ℕ}
variable {x : I → X} {B : I → Data F} {N K J ℓ : I → ℕ}
  {V : I → Plate F} {D : I → Ids} {Q : I → Index} {Y : I → Stick F}
variable {S : I → Strip F}
open NR53.Front.Look
variable {E : I → Keys} {R : I → Reserve.Dir} {A : I → Mem ℕ} {P : I → ℕ}
variable {U : I → Tablet F}
variable {L : I → Union.Links} {A₀ : I → Bool}
variable {a : Data F} {p p' : Tablet F} {q : Index} {t : ℕ}
  {d₀ d₁ : Ids} {D' : I → Ids} {U' : I → Tablet F} {L₀ : I → ℕ}
variable {r : Tablet F} {bit : Bool} {W : I → Tablet F}
variable {z : Agenda} {u : Inbox} {s : Sides} {g : OrderTree.Log.Book}
variable {h : Splice.Settings F} {f f' : LineUp F} {ℓ₀ : ℕ} {τ : ℝ}
variable {M : I → Splice.Settings F} {E₁ E₂ : I → LineUp F} {R₁ R₂ : I → ℕ}
variable {f'' : LineUp F} {l c e m₀ : ℕ} {L₁ : I → ℕ}
variable {j₁ i₁ t₁ : X → ℕ} {p₁ : X → Pane F}
variable {D₀ : I → ShiftSource F}
variable {Y₀ Y₁ : Mem Bool} {o : Office F} {g₀ : Bins} {d : Ids} {u₀ u₁ : Agenda}
variable {C : I → Reserve.Config F} {ZZ : I → Pause F} {A₂ : I → Sides} {b₀ : X → Mem ℕ} {g₁ : X → OrderTree.Log.Book}
variable {ρ₀ ρ₁ : Bool} {k' t' : ℕ} {y₀ y₁ : LineUp F}
variable {b : Directory} {B₀ : I → Directory} {E₃ : I → LineUp F} {s' : Sides}
variable {ptr : Head.Pointers} {u₀' : Shelf} {q₁ : Index}
variable {Z : I → Mem Bool} {A₁ : I → Inbox} {c₀ : X → Reserve.Config F}
variable {v₀ : X → Badge} {r₀ : X → Mem ℕ} {e₀ : X → Reserve.Event} {b₂ : X → Mem Bool}
  {h₀ : X → Inbox} {y₂ : X → ℕ} {b₃ : X → Data F} {m₂ : X → Splice.Settings F}
open Finset
variable {q₂ : Index} {u₂ : ℕ → ℕ × ℕ}
variable {dₐ : Alarm.Record} {Dₐ : I → Alarm.Record} {Wₐ : I → Shelf}

abbrev FinalInput (F : Type) := Alarm.Record × Request F

def fill (z : FinalInput F) : Request F :=
  let m := z.2.1.2.1.2.2.1
  let q := z.2.2.2.1.2.1.2.1
  let ids := (nearbyList m z.1 q).1
  (z.2.1,z.2.2.1,z.2.2.2.1,(z.1.1,ids),z.2.2.2.2.2)

def fillCost (z : FinalInput F) :=
  let q := z.2.2.2.1.2.1.2.1
  z.1.1 + listCost q (q 0).1 + 1

theorem fill_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (FinalInput F) (Request F)) (C : ℕ),
      ∀ z, (p.run z).1 = fill z ∧ (p.run z).2 ≤ C * fillCost z := by
  let T := fun z : FinalInput F => (fillCost z:ℝ)
  have h : Budget T := fun z => by simp [T,fillCost];positivity
  have a := Paid.input (F:=F) (a:=id (α:=FinalInput F)) (T:=T)
  have r := a.snd
  have e := paid_nearby r.fst.snd.fst.snd.snd.fst a.fst
    r.snd.snd.fst.snd.fst.snd.fst h
    (fun z => Nat.cast_le.mpr (by unfold fillCost;dsimp only [id];omega))
    (fun z => Nat.cast_le.mpr (by unfold fillCost;dsimp only [id];omega))
  have v : Paid F id fill T :=
    r.fst.pair (r.snd.fst.pair (r.snd.snd.fst.pair
      ((a.fst.fst.pair e.fst).pair r.snd.snd.snd.snd)))
  obtain ⟨p,C,w⟩ := v
  exact ⟨p,C,fun z => ⟨(w z).1,by exact_mod_cast
    (show ((p.run z).2:ℝ) ≤ (C:ℝ)*(fillCost z:ℝ) from (w z).2)⟩⟩

/-! Rescale amortized budgets and account for list construction before a call. -/
theorem Evolves.before (e : Evolves q q₁) (g : Good q) (v : More base q₁ t) :
    More base q t := by
  obtain ⟨_,h⟩ := e.more
  refine ⟨fun _ => g,?_,fun _ => Nat.zero_le _,?_⟩
  · intro i j _ l
    obtain ⟨k,u,_⟩ := l
    exact absurd u (Nat.not_lt_zero k)
  · exact fun W => (sum_le_sum fun i _ => h.bigger i).trans (v.total W)

theorem rescale {x C K a b : ℕ} (pos : 0 < C)
    (e : x + C*a ≤ C*b) (l : C ≤ K) : x + K*a ≤ K*b := by
  have h := Nat.le_of_mul_le_mul_left ((Nat.le_add_left ..).trans e) pos
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  simp only [Nat.add_mul]
  have := Nat.mul_le_mul_left k h
  omega

theorem prepend {r C t K a b u v y D R : ℕ}
    (h : 0 < C) (p : 0 < R) (e : t + C*a ≤ C*((u+v)*R+b))
    (d : r ≤ K*D) (z : v+D ≤ y) :
    r+t + (C+K)*a ≤ (C+K)*((u+y)*R+b) := by
  have a₀ := rescale h e (Nat.le_add_right C K)
  have b₀ := d.trans (Nat.mul_le_mul (Nat.le_add_left K C) (Nat.le_mul_of_pos_right D p))
  have c₀ : (u+v)*R+b+D*R ≤ (u+y)*R+b := by
    have := Nat.mul_le_mul_right R (show u+v+D ≤ u+y by omega)
    rw [Nat.add_mul (u+v)] at this
    omega
  apply le_trans _ (Nat.mul_le_mul_left (C+K) c₀)
  rw [Nat.mul_add (C+K) _ (D*R)]
  omega

def lastAllotment (d t β : ℕ) := 5*(d+t+1)*(β+1)

theorem last_allocation (m : ℕ) (d : Alarm.Record) (h : Splice.Settings F)
    (v : More base q t) :
    let ids := (nearbyList m d q).1
    volume q h (fun _ => false) ids + (d.1 + listCost q (q 0).1 + 1) ≤
      lastAllotment d.1 t h.1.2.2.2.2 := by
  let l := (nearbyList m d q).1
  let r := h.1.2.2.2.2+1
  have y := terminal_volume (d:=l) (nearby_exact ..).1 v h
  have e := expand_cost v
  have a := Nat.mul_le_mul_right r (nearby_size m d v)
  have b := Nat.le_mul_of_pos_right (d.1+3*t+1) (show 0 < r from Nat.succ_pos _)
  have c := Nat.mul_le_mul_right r (show d.1+3*t+1+(2*d.1+2*t) ≤ 5*(d.1+t+1) by omega)
  rw [Nat.add_mul (d.1+3*t+1)] at c
  change volume q h (fun _ => false) l + _ ≤ 5*(d.1+t+1)*r
  change l.1*r ≤ _ at a
  change _ ≤ t + l.1*r at y
  omega

end NR53.Reserve.Bundle
