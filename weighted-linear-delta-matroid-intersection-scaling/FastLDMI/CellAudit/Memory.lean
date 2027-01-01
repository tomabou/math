import FastLDMI.CellAudit.Register
import FastLDMI.Global.Cache.Read
import FastLDMI.Global.Cache.Update
import FastLDMI.Global.Cache.Pivot
import FastLDMI.Global.Cache.Report

/-! The cold start, both revisions and the exact returned table. -/

namespace FastLDMI.CellAudit
open Matrix Finset LDMI Global Pulse
open Global.Slate Global.Finder Global.Spoke
noncomputable section

variable {V W K : Type} [DecidableEq V] [DecidableEq W] [Field K]
  {σ : Solver K}
variable [Fintype V] [Fintype W] [DecidableEq K] {R : Register V W K}

open Global.Passage

def Stored (σ : Solver K) (x : Cache.Memory V W K) := Sound σ x.2.2.1

variable (q : Device V W) (X : Arbor.Store V K) {x : Cache.Memory V W K}

omit [Fintype W] [DecidableEq K] in
theorem fresh (B : Matrix V V K) : Sound σ (Cache.fresh q B).val.1 := by
  change Sound σ (Slate.empty q.c.v (none : Option (Item V W K))).val
  rw [Slate.empty_val]
  intro _ _ _ h
  contradiction

theorem start (σ : Solver K) (mate : V → V) (B : Matrix V V K) :
    Stored σ (Cache.start q σ X mate B).val :=
  Sound.run true q mate (Slate.empty q.c.v false).val (x:=(Cache.fresh q B).val)
    (fresh q B) (Cache.organize q X).val.1

theorem Stored.revise (h : Stored σ x) (old new : V → V) (D : Finset V)
    (f : Cache.Shift V W K) (p : ∀ y, (f y).val.1 = y.1) :
    Stored σ (Cache.revise q σ X old new D f x).val := by
  let S := (Cache.organize q X).val.1
  let k := (Seek.run q.c.v D x.2.1 S).val
  let y := (Lineup.run false q σ old k x.1 x.2.2).val
  have a : Sound σ y.1 := Sound.run false q old k (x:=x.2.2) h x.1
  have b : Sound σ (f y).val.1 := by rw [p]; exact a
  exact Sound.run true q new k (x:=(f y).val) b S

theorem Stored.keep (h : Stored σ x) (old new : V → V) (D : Finset V) :
    Stored σ (Cache.revise q σ X old new D Pulse.ref x).val :=
  h.revise q X _ _ _ _ (fun _ => rfl)

theorem Stored.replace (h : Stored σ x) (old new : V → V) (D : Finset V) (g : MM.Kernels) :
    Stored σ (Cache.revise q σ X old new D (Cache.replace q g D) x).val :=
  h.revise q X _ _ _ _ (fun _ => rfl)

omit [Fintype W] [DecidableEq K] in
theorem Stored.readout (h : Stored σ x) (y : V) :
    Supplied σ W (Cache.readout q y X x).val.2 :=
  Sound.load h q.c.v X.q y (Slate.number q.c.v q.c.v.indices X.m).val

end
end FastLDMI.CellAudit

/-! The length-tagged cargo starts fresh and retains the same procedure sources on each update. -/

namespace FastLDMI.CellAudit
open Matrix Finset LDMI LDMI.Check Global Global.Cache Pulse
noncomputable section

variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
  [Field K] [DecidableEq K] {n : ℕ} {r : Rig T I K n} {G : Cargo T I K}

def Kept (r : Rig T I K n) (G : Cargo T I K) :=
  G = none ∨ ∃ x : Dock T I K n, G = stored x ∧ Stored r.solver x

omit [Fintype T] [Fintype I] [DecidableEq K] in
theorem absent (r : Rig T I K n) : Kept r none := Or.inl rfl

theorem installed (r : Rig T I K n) (X : Arbor.Store (Axes T I) K) (A : Mat (Axes T I) K) :
    Kept r (r.install X A).val := by
  simp only [Rig.install,bind_val,(r.run _).1,(save_ok _).1]
  exact Or.inr ⟨_,rfl,start r.device X r.solver _ _⟩

theorem Kept.adjust (h : Kept r G) (Y : Arbor.Store (Axes T I) K)
    (m : Pulse (Finset (Axes T I)))
    (f : Chip T I n → Finset (Axes T I) → Shift (Axes T I) (Aux T I n) K)
    (a : ∀ q D y, (f q D y).val.1 = y.1) :
    Kept r (r.adjust Y m f G).val := by
  rcases h with rfl | ⟨x,rfl,k⟩
  · exact absent r
  simp only [Rig.adjust,bind_val,(take_ok _).1,Pulse.cases,(r.run _).1,(save_ok _).1]
  exact Or.inr ⟨_,rfl,k.revise _ _ _ _ _ _ (a _ _)⟩

theorem Kept.update (h : Kept r G) (l : Finset T) (Y : Arbor.Store (Axes T I) K) :
    Kept r (r.update l Y G).val := by
  simp only [Rig.update,bind_val,test_val]
  split
  · exact h.adjust _ _ _ fun _ _ _ => rfl
  exact h

theorem Kept.next (h : Kept r G) (Y : Arbor.Store (Axes T I) K)
    (t : Finset T) (d : Finset I) :
    Kept r (r.next Y t d G).val :=
  h.adjust Y (Forward.selectedAxes r.axes t d)
    (fun q D => Cache.replace q r.mm D) (fun _ _ _ => rfl)

theorem Kept.prepare (h : Kept r G) (X : Arbor.Store (Axes T I) K)
    (arg : Finset T × ℕ × ℕ) {v : Rig.Exposed T I K}
    (a : (r.prepare (X,G,arg)).val = some v) :
    Supplied r.solver (Aux T I n) v.2.2.1 := by
  rcases h with rfl | ⟨x,rfl,k⟩
  · contradiction
  simp only [Rig.prepare,bind_val,Pulse.fst,Pulse.snd,(take_ok _).1,Pulse.cases,
    Option.some.injEq,ref_val] at a
  subst v
  exact k.readout r.device X r.src

end
end FastLDMI.CellAudit
