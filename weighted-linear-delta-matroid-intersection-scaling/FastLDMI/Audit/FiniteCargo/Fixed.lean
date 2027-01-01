import FastLDMI.Audit.FiniteCargo.Tables
import FastLDMI.Global.Cache.Read
import FastLDMI.Global.Cache.Update
import FastLDMI.Global.Cache.Pivot
import FastLDMI.Global.Cache.Report

/-! A tagged cargo retains the same width as the rig. Fixed gives a uniform row bound, while Bounded allows an arbitrary finite input bound. -/

namespace FastLDMI.FiniteCargo
open LDMI LDMI.Check Global Global.Cache Pulse
noncomputable section

variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
  [Field K] [DecidableEq K] {n L : ℕ} {r : Rig T I K n} {G : Cargo T I K}

def Fixed (_r : Rig T I K n) (L : ℕ) (G : Cargo T I K) : Prop :=
  G = none ∨ ∃ x : Dock T I K n, G = stored x ∧ Within L x

def Bounded (_r : Rig T I K n) (G : Cargo T I K) : Prop :=
  G = none ∨ ∃ x : Dock T I K n, G = stored x ∧ Stored x

omit [Fintype T] [Fintype I] [DecidableEq K] in
theorem Fixed.absent (r : Rig T I K n) : Fixed r L none := Or.inl rfl

omit [Fintype T] [Fintype I] [DecidableEq K] in
theorem Fixed.bounded (h : Fixed r L G) : Bounded r G := by
  rcases h with h | ⟨x,e,k⟩
  · exact Or.inl h
  exact Or.inr ⟨x,e,L,k⟩

omit [Fintype T] [Fintype I] [DecidableEq K] in
theorem Bounded.enlarge (h : Bounded r G) :
    ∃ L, 2 < L ∧ r.axes.len < L ∧ Fixed r L G := by
  rcases h with h | ⟨x,e,M,k⟩
  · exact ⟨r.axes.len+3,by omega,by omega,Or.inl h⟩
  exact ⟨M+r.axes.len+3,by omega,by omega,Or.inr ⟨x,e,k.mono (by omega)⟩⟩

variable (u : 2 < L) (w : r.axes.len < L)
include u w

theorem fixed_install (X : Arbor.Store (Axes T I) K) (A : Mat (Axes T I) K) :
    Fixed r L (r.install X A).val := by
  simp only [Rig.install,bind_val,(r.run _).1,(save_ok _).1]
  exact Or.inr ⟨_,rfl,start r.device r.solver X u w _ _⟩

theorem Fixed.adjust (h : Fixed r L G) (Y : Arbor.Store (Axes T I) K)
    (m : Pulse (Finset (Axes T I)))
    (f : Chip T I n → Finset (Axes T I) → Shift (Axes T I) (Aux T I n) K)
    (a : ∀ q D y, (f q D y).val.1 = y.1) :
    Fixed r L (r.adjust Y m f G).val := by
  rcases h with rfl | ⟨x,rfl,k⟩
  · exact Fixed.absent r
  simp only [Rig.adjust,bind_val,(take_ok _).1,Pulse.cases,(r.run _).1,(save_ok _).1]
  exact Or.inr ⟨_,rfl,k.revise r.device r.solver Y u w _ _ _ _ (a _ _)⟩

theorem Fixed.update (h : Fixed r L G) (l : Finset T) (Y : Arbor.Store (Axes T I) K) :
    Fixed r L (r.update l Y G).val := by
  simp only [Rig.update,bind_val,test_val]
  split
  · exact h.adjust u w _ _ _ fun _ _ _ => rfl
  exact h

theorem Fixed.next (h : Fixed r L G) (Y : Arbor.Store (Axes T I) K)
    (t : Finset T) (d : Finset I) :
    Fixed r L (r.next Y t d G).val :=
  h.adjust u w Y (Forward.selectedAxes r.axes t d)
    (fun q D => Cache.replace q r.mm D) (fun _ _ _ => rfl)

end
end FastLDMI.FiniteCargo
