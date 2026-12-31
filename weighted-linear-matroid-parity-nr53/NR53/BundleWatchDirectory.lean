import NR53.BundlePriorStamps

/-! Each waiting axis is indexed by exactly one child hub on its own side, independently of present eligibility. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look
open Finset Reserve Alarm
variable {F X Y Z : Type} [Field F] [DecidableEq F] {n m i j : ℕ}
open Skew Skew.Hubs Wedge

variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
variable (w : Look R x P) {ρ : Fin n → ℕ} {z : Carried F} {base : Mem ℕ}
  {ds : List Alarm.Record} {d : Alarm.Record}
open Stages Phys Phys.Bands Activity Pilot
open Scope
variable {r : ℕ} {v : Held.Frame F}
variable {v' : Held.Frame F} {s : Pocket F} {i₀ k t : ℕ} {e : Engine F}
variable {a : Film F}
variable {c : Device F} {s' : Pocket F} {z' : Carried F}

open EchoCheck Skew.Hubs.Delayed
variable {q : Reel F} {π₀ : Alarm.Plan} (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Classical
variable {ρ' : Fin n → ℕ} {A : Posted F (Fin n)} {l : ℕ}
variable {u v₀ : Delayed.Desk F w.peel.Tops (Fin n)}
  {Z₀ : Fin n → Finset w.peel.Free} {i₁ : Fin n} {b : ℕ}
variable {β : ℕ} {s₁ : Reserve.Station F} {Q : Reserve.Index} {j₁ : Fin n}
open Matrix Wedge.Ladder
variable {L : Set (Fin n)} {V : w.afterHubs.Resolution} {N : ℕ}
  {f : Cursor F} {Y : Mem Bool}
open Skew.Hubs.EndTime
variable {old pins names : Mem ℕ} {k₁ : Fin n}
variable {B T : ℕ} {p₀ p₁ : Mem ℕ} {u₀ u₁ : Delayed.Desk F w.peel.Tops (Fin n)}
variable {i₂ : Fin n} {v₁ v₂ : Delayed.Desk F w.peel.Tops (Fin n)}
  {k₂ r₂ t₂ : ℕ}
open OrderTree
variable {J α ω : ℕ} {S T₁ : Finset ℕ} {G G' : OrderTree.Log.Book} {σ : Fin n → Bool}
variable {C : Mem (ℕ × F)} {a₀ : Front.Data F} {m₀ : Stick F}
open Reserve.Splice
variable {extras : Mem ℕ} {M : Table F w.peel.Tops (Fin n)}
variable {tips : Mem ℕ} {g₀ : w.peel.Tops} {s₀ : Strip F}
variable {d₀ : Reserve.Dir} {j₀ : ℕ} {hd₀ : Reserve.Header}
variable {A' : Posted F (Fin n)} {M' : Table F w.peel.Tops (Fin n)}
  {raw : Reserve.Header} {d₁ : Reserve.Dir}
variable {p : Tablet F}
variable {pool₀ : Keys} {z₀ : Fin n → F} {link : Union.Links} {targets : Fin n → Prop}
variable {ids : Ids}
variable {pane : Reserve.Pane F} {bit : Bool}
variable {p' : Tablet F} {ds₀ ds₁ : Ids}
variable {b₁ : ℕ} {o : Office F} {Q' : Reserve.Index}
variable {pₐ : Reserve.Policy F} {a₁ a₂ : Agenda} {zₐ z_b : Reserve.Queue F}
  {b' r₀ : ℕ}
variable {Y₀ : Mem Bool} {r_b : Mem ℕ} {uₐ : Inbox} {sₐ : Sides}
  {yₐ y_b : Foyer F} {v₃ : Delayed.Desk F w.peel.Tops (Fin n)}
variable {j₂ : ℕ}
variable {cert : Badge}
variable {f₀ f₁ : LineUp F} {ℓ₀ : ℕ} {m₁ : PriorityTree.Board}
  {M₁ : Log.Marks} {h₁ : Splice.Settings F}
variable {S' T' : Finset ℕ} {l₁ j₁' : ℕ}
variable {ag : Agenda} {grp : PriorityTree.Board}
variable {j₀' : Fin n} {m' : Hubs.Cell F (Fin n)}
variable {board : PriorityTree.Board}
variable {Sₐ : Reserve.Shifts F} {rₐ : Mem ℕ} {oₐ : Reserve.Log F}
variable {f₂ f₃ : Pause F}
variable {d₂ : ShiftSource F}
variable {ℓ : ℕ} {num : Scope.Plate F} {man : Manual F}
variable {y₁ y₂ : Mem Bool}
open Reserve.Bundle
variable {b₀ : Bundle.Directory} {t₃ r₃ k₃ j₃ : ℕ}
open Reserve.Head
variable {ptr : Head.Pointers} {M₀ : PriorityTree.Board} {z₂ : Reserve.Queue F}

def Roster (b : Bundle.Directory) :=
  ∀ (v : Bool) k, Exact (Bundle.choose b v k) ∧
    ∀ i, hit (Bundle.choose b v k) i ↔ ∃ j : Fin n, j.val = i ∧
      (w.childHub j).val = k ∧ w.guide.velocity j = 1 ∧ w.dye j = v

theorem Roster.together (r : w.Roster b₀) (a : InputOK w.afterHubs a₀) :
    Together a₀ b₀ := by
  intro v i j h
  obtain ⟨p,rfl,rfl,_⟩ := ((r v i).2 j).mp h
  rw [a.hub,a.hub,childHub,w.afterHubs.own]

theorem Roster.organized (r : w.Roster b₀)
    (l : ∀ v, Exact (sideAt sₐ v))
    (m : ∀ v k, hit (sideAt sₐ v) k → 0 < (Bundle.choose b₀ v k).1.1) :
    Organized b₀ sₐ := by
  intro v
  refine ⟨(l v).1,fun i _ => (r v i).1.1,m v,?_⟩
  intro i j _ _ k g a
  obtain ⟨p,rfl,rfl,_⟩ := ((r v i).2 k).mp g
  obtain ⟨q,e,rfl,_⟩ := ((r v j).2 p.val).mp a
  rw [show q = p from Fin.ext e]

theorem Roster.inside (r : w.Roster b₀) (o : Organized b₀ sₐ)
    (v : Bool) (i : ℕ) (p : hit (sideAt sₐ v) i) :
    ∃ j : Fin n, (w.childHub j).val = i ∧ hit (sideAt (Bundle.contents b₀ sₐ) v) j.val := by
  have z : hit (Bundle.choose b₀ v i) ((Bundle.choose b₀ v i).1.2 0) :=
    ⟨0,(o v).present i p,rfl⟩
  obtain ⟨j,e,h,_⟩ := ((r v i).2 _).mp z
  refine ⟨j,h,?_⟩
  rw [contents_side,expand_hit]
  exact ⟨i,p,e.symm ▸ z⟩

theorem Roster.hit_iff (r : w.Roster b₀) (v : Bool) (i : Fin n) :
    hit (sideAt (Bundle.contents b₀ sₐ) v) i.val ↔
      hit (sideAt sₐ v) (w.childHub i).val ∧ w.guide.velocity i = 1 ∧ w.dye i = v := by
  rw [contents_side,expand_hit]
  constructor
  · rintro ⟨k,m,h⟩
    obtain ⟨p,e,rfl,y⟩ := ((r v k).2 _).mp h
    obtain rfl : p = i := Fin.ext e
    exact ⟨m,y⟩
  rintro ⟨g,h⟩
  exact ⟨_,g,((r v _).2 _).mpr ⟨i,rfl,rfl,h⟩⟩

end NR53.Front.Look
